import PredictiveMemory.BUpperWordPredictor

/-! Finite positive reconstruction of the chord moment vectors. All measures
before pushforward are supported on the finite library of chord nodes. -/
noncomputable section
open Set Metric Filter
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

def boundedAtoms (N : ℕ) (M : ℝ) := {μ : State N // (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i ≤ M}

private def mixAtoms {K N : ℕ} (p : Fin K → State N) : State K →L[ℝ] State N :=
  ∑ i, (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin K => ℝ) i).smulRight (p i)

private theorem mixAtoms_apply {K N : ℕ} (p : Fin K → State N) (w : State K) :
    mixAtoms p w = ∑ j, w j • p j := by simp [mixAtoms,ContinuousLinearMap.sum_apply]

/-- For every bounded positive input distribution, decoding approximate features
returns another bounded positive distribution with uniformly close features.
The number of sampled distributions is unrestricted fixed lookup data. Including
a constant feature controls the returned mass to the same tolerance. -/
theorem positive_moment_lookup {N D : ℕ} (φ : Fin D → Fin N → ℝ) (hf : ∀ k i, |φ k i| ≤ 1)
    {M ν : ℝ} (hM : 0 ≤ M) (hν : 0 < ν) :
    ∃ decode : State D → State N, LocallyLipschitz decode ∧
    (∀ y, (∀ i, 0 ≤ decode y i) ∧ ∑ i, decode y i ≤ M) ∧
    ∀ (μ : boundedAtoms N M) (y : State D), dist y (momentTable φ μ.val) ≤ ν →
      dist (momentTable φ (decode y)) (momentTable φ μ.val) ≤ 9*ν := by
  let V := momentTable φ
  letI : Nonempty (boundedAtoms N M) := ⟨⟨0,fun _ => le_rfl,by simpa using hM⟩⟩
  have hb (μ : boundedAtoms N M) : dist (V μ.val) 0 ≤ M := by
    rw [dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg hM).mpr
    intro k
    rw [show V μ.val k = ∑ i, φ k i*μ.val i from momentTable_apply ..,Real.norm_eq_abs]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply LE.le.trans _ μ.property.2
    exact Finset.sum_le_sum fun i _ => by rw [abs_mul,abs_of_nonneg (μ.property.1 i)]; simpa using mul_le_mul_of_nonneg_right (hf k i) (μ.property.1 i)
  obtain ⟨K,hK,p,hnet⟩ := finite_samples (fun μ : boundedAtoms N M => V μ.val) 0 hb hν
  let v (j : Fin K) := V (p j).val
  let w := lookup v ⟨0,hK⟩ ν
  have hn y j : 0 ≤ w y j := lookup_nonneg v _ hν y j
  have hsum y : ∑ j, w y j = 1 := lookup_sum v _ hν y
  let decode (y : State D) := mixAtoms (fun j => (p j).val) (w y)
  have hmix (y : State D) : decode y = ∑ j, w y j • (p j).val := mixAtoms_apply ..
  have hc (y : State D) (i : Fin N) : decode y i = ∑ j, w y j*(p j).val i := by
    rw [hmix]; simp [Finset.sum_apply]
  refine ⟨decode,(mixAtoms (fun j => (p j).val)).lipschitz.locallyLipschitz.comp (lookup_regular v _ hν),fun y => ⟨?_,?_⟩,fun μ y hy => ?_⟩
  · intro i; rw [hc]; exact Finset.sum_nonneg fun j _ => mul_nonneg (hn _ _) ((p j).property.1 i)
  · simp_rw [hc]
    rw [Finset.sum_comm]
    calc ∑ j, ∑ i, w y j*(p j).val i = ∑ j, w y j*(∑ i, (p j).val i) := by simp [Finset.mul_sum]
         _ ≤ ∑ j, w y j*M := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (p j).property.2 (hn _ _)
         _ = M := by rw [← Finset.sum_mul,hsum,one_mul]
  · obtain ⟨j,hj⟩ := hnet μ
    have near : ∃ j, dist y (v j) ≤ 7*ν := ⟨j,(dist_triangle y (V μ.val) (v j)).trans (by linarith only [hy,hj,hν])⟩
    have close : dist (V (decode y)) y ≤ 8*ν := by
      apply (dist_pi_le_iff (by positivity : 0 ≤ 8*ν)).mpr
      intro k
      have e : V (decode y) k - y k = ∑ j, w y j*(v j k-y k) := by
        rw [hmix,map_sum,Finset.sum_apply]
        simp only [map_smul,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hsum,one_mul,v]
      rw [Real.dist_eq,e]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc ∑ j, |w y j*(v j k-y k)| ≤ ∑ j, w y j*(8*ν) := by
             apply Finset.sum_le_sum; intro j _
             rw [abs_mul,abs_of_nonneg (hn _ _)]
             rcases (hn y j).eq_or_lt with hz | hp
             · simp [←hz]
             · apply mul_le_mul_of_nonneg_left _ hp.le
               have h := lookup_support v ⟨0,hK⟩ hν y near j hp
               exact (dist_le_pi_dist (v j) y k).trans ((dist_comm _ _).trans_le h.le)
           _ = 8*ν := by rw [← Finset.sum_mul,hsum,one_mul]
    exact (dist_triangle _ y _).trans (by linarith only [close,hy])

end PredictiveMemory.Cubic
