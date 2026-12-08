import PredictiveMemory.BUpperMomentLookup

/-! Converting feature error to a uniform test error, proportional to the
mass that is actually compressed plus an arbitrary additive tolerance. -/
noncomputable section
open Set Metric Filter
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

def atomRead {N : ℕ} (μ : State N) (f : Fin N → ℝ) : ℝ := ∑ i, μ i*f i

private theorem atomRead_approx {N : ℕ} (μ : State N) (hn : ∀ i, 0 ≤ μ i) {f g : Fin N → ℝ} {e : ℝ}
    (ha : ∀ i, |f i-g i| ≤ e) : |atomRead μ f-atomRead μ g| ≤ (∑ i, μ i)*e := by
  simp only [atomRead,← Finset.sum_sub_distrib,← mul_sub,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum; intro i _
  rw [abs_mul,abs_of_nonneg (hn i)]; exact mul_le_mul_of_nonneg_left (ha i) (hn i)

private theorem atomRead_features {N D : ℕ} (μ : State N) (φ : Fin D → Fin N → ℝ) (c : State D) :
    atomRead μ (fun i => ∑ j, c j*φ j i) = ∑ j, c j*(momentTable φ μ j) := by
  simp only [atomRead,momentTable_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- Given any analytic-feature error e, assign arbitrary additive tolerance τ
to the fixed decoder. Accurate moment data for a true measure of mass m give
uniform error ≤ 2e·m + τ for all functions sharing the specified feature and
coefficient bounds. The decoder also preserves positivity and the mass cap. -/
theorem positive_moment_readout {N D : ℕ} (φ : Fin D → Fin N → ℝ) (hf : ∀ k i, |φ k i| ≤ 1)
    (k₀ : Fin D) (hconst : ∀ i, φ k₀ i = 1) {M A e τ : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (he : 0 ≤ e) (hτ : 0 < τ) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ decode : State D → State N, LocallyLipschitz decode ∧
    (∀ y, (∀ i, 0 ≤ decode y i) ∧ ∑ i, decode y i ≤ M) ∧
    ∀ (μ : boundedAtoms N M) (y : State D), dist y (momentTable φ μ.val) ≤ ν →
      ∀ (f : Fin N → ℝ) (c : State D), (∀ j, |c j| ≤ A) →
        (∀ i, |f i-∑ j, c j*φ j i| ≤ e) →
        |atomRead (decode y) f - atomRead μ.val f| ≤ 2*e*(∑ i, μ.val i) + τ := by
  let H := 9*(e+D*A)+1
  have hH : 0 < H := by dsimp [H]; positivity
  let ν := τ/H
  have hν : 0 < ν := div_pos hτ hH
  obtain ⟨decode,hd,hpos,hlook⟩ := positive_moment_lookup φ hf hM hν
  refine ⟨ν,hν,decode,hd,hpos,fun μ y hy f c hc ha => ?_⟩
  let approx (i : Fin N) := ∑ j, c j*φ j i
  have h₁ := atomRead_approx (decode y) (hpos y).1 ha
  have h₂ := atomRead_approx μ.val μ.property.1 ha
  have hdist := hlook μ y hy
  have hm (v : State N) : momentTable φ v k₀ = ∑ i, v i := by simp [momentTable_apply,hconst]
  have hmass : ∑ i, decode y i ≤ ∑ i, μ.val i + 9*ν := by
    have hh := (dist_le_pi_dist (momentTable φ (decode y)) (momentTable φ μ.val) k₀).trans hdist
    rw [Real.dist_eq,hm,hm] at hh
    linarith only [(le_abs_self _).trans hh]
  have hmid : |atomRead (decode y) approx - atomRead μ.val approx| ≤ (D:ℝ)*(A*(9*ν)) := by
    simp only [approx,atomRead_features,← Finset.sum_sub_distrib,← mul_sub]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc ∑ j, |c j*(momentTable φ (decode y) j-momentTable φ μ.val j)| ≤ ∑ _j : Fin D, A*(9*ν) := by
           apply Finset.sum_le_sum; intro j _
           rw [abs_mul]; exact mul_le_mul (hc j) ((dist_le_pi_dist _ _ j).trans hdist) (abs_nonneg _) hA
         _ = _ := by simp
  have htri := abs_sub_le (atomRead (decode y) f) (atomRead (decode y) approx) (atomRead μ.val f)
  have htri' := abs_sub_le (atomRead (decode y) approx) (atomRead μ.val approx) (atomRead μ.val f)
  rw [abs_sub_comm (atomRead μ.val approx)] at htri'
  have hbudget : ν*H = τ := div_mul_cancel₀ _ hH.ne'
  dsimp only [H] at hbudget
  nlinarith only [htri,htri',h₁,h₂,hmid,mul_le_mul_of_nonneg_right hmass he,hbudget,hν]

end PredictiveMemory.Cubic
