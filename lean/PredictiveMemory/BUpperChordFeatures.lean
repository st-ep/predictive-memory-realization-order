import PredictiveMemory.BUpperMomentLookup
import PredictiveMemory.BUpperChordHolomorphy
import PredictiveMemory.BUpperTaylor

/-! Local Taylor moments on finitely many overlapping parameter disks.
Patch labels are fixed data of the finite chord library. -/
noncomputable section
open Set Filter Metric Complex Finset
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

private theorem taylor_at_chord {ρ : ℝ} (hρ : 0 < ρ) (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (⋃ p : unitInterval, ball (p.val:ℂ) ρ))
    (hB : ∀ z ∈ ⋃ p : unitInterval, ball (p.val:ℂ) ρ, ‖F z‖ ≤ 20) (q : unitInterval) (d : ℕ) :
    ∃ A : ℕ → ℂ, (∀ k, ‖A k‖ ≤ 20) ∧ ∀ t : ℝ, |t-q.val| < ρ/4 →
      ‖F t - ∑ i ∈ range d, A i*(((t-q.val)/(ρ/2):ℝ):ℂ)^i‖ ≤ 40*(1/2:ℝ)^d := by
  let atZ (z : ℂ) := (q.val:ℂ) + z*((ρ/2:ℝ):ℂ)
  let G := F ∘ atZ
  have hmem (z : ℂ) (hz : ‖z‖ ≤ (1:ℝ)) : atZ z ∈ ⋃ p : unitInterval, ball (p.val:ℂ) ρ := by
    apply mem_iUnion.mpr ⟨q,?_⟩
    rw [mem_ball,dist_eq_norm]
    simp only [atZ,add_sub_cancel_left,norm_mul,Complex.norm_of_nonneg (half_pos hρ).le]
    exact (mul_le_of_le_one_left (half_pos hρ).le hz).trans_lt (half_lt_self hρ)
  have hclosed : DifferentiableOn ℂ G (closedBall 0 1) :=
    hF.comp ((differentiableOn_const _).add (differentiableOn_id.mul (differentiableOn_const _)))
      (fun z hz => hmem z (mem_closedBall_zero_iff.mp hz))
  have hG : DiffContOnCl ℂ G (ball 0 1) :=
    ⟨hclosed.mono ball_subset_closedBall,hclosed.continuousOn.mono closure_ball_subset_closedBall⟩
  let A := fun k : ℕ => (k.factorial:ℂ)⁻¹ * iteratedDeriv k G 0
  obtain ⟨hA,hpoly⟩ := unit_taylor_bound hG (fun z hz => hB _ (hmem z (mem_sphere_zero_iff_norm.mp hz).le)) d
  refine ⟨A,hA,fun t ht => ?_⟩
  let s := (t-q.val)/(ρ/2)
  have hs : |s| ≤ 1/2 := by
    rw [abs_div,abs_of_pos (half_pos hρ),div_le_iff₀ (half_pos hρ)]; linarith
  have he : atZ (s:ℂ) = (t:ℂ) := by
    dsimp only [atZ,s]; norm_cast; field_simp; ring
  simpa only [G,Function.comp_apply,he] using hpoly (s:ℂ) (by simpa using hs)

/-- One constant mass mode and K·d real Taylor modes serve every bounded
analytic chord test. K depends only on the fixed tube radius. The basis
locations and all samples can be chosen before the test. -/
theorem chord_moment_features {ρ : ℝ} (hρ : 0 < ρ) : ∃ K : ℕ, 0 < K ∧
    ∀ (d N : ℕ) (node : Fin N → unitInterval), ∃ φ : Fin (K*d+1) → Fin N → ℝ,
      (∀ i, φ 0 i = 1) ∧ (∀ j i, |φ j i| ≤ 1) ∧
      ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (⋃ p : unitInterval, ball (p.val:ℂ) ρ) →
        (∀ z ∈ ⋃ p : unitInterval, ball (p.val:ℂ) ρ, ‖F z‖ ≤ 20) →
        ∃ c : State (K*d+1), (∀ j, |c j| ≤ 20) ∧ ∀ i,
          |(F (node i).val).re - ∑ j, c j*φ j i| ≤ 40*(1/2:ℝ)^d := by
  classical
  have hpoint (p : unitInterval) : dist p.val 0 ≤ 1 := by simpa [Real.dist_eq,abs_of_nonneg p.property.1] using p.property.2
  obtain ⟨K,hK,center,hcover⟩ := finite_samples (fun p : unitInterval => p.val) 0 hpoint (show 0 < ρ/4 by positivity)
  refine ⟨K,hK,fun d N node => ?_⟩
  choose patch hpatch using fun i => hcover (node i)
  let val (i : Fin N) := ((node i).val-(center (patch i)).val)/(ρ/2)
  have hv i : |val i| ≤ 1/2 := by
    dsimp [val]; rw [abs_div,abs_of_pos (half_pos hρ),div_le_iff₀ (half_pos hρ)]
    linarith only [show |(node i).val-(center (patch i)).val| < ρ/4 from hpatch i]
  let ix := (finProdFinEquiv : Fin K × Fin d ≃ Fin (K*d))
  let v (i : Fin N) (j : Fin (K*d)) := if (ix.symm j).1=patch i then (val i)^(ix.symm j).2.val else 0
  let φ (j : Fin (K*d+1)) (i : Fin N) : ℝ := Fin.cases (1:ℝ) (v i) j
  refine ⟨φ,fun _ => rfl,fun j i => ?_,fun F hF hB => ?_⟩
  · refine Fin.cases (by norm_num [φ]) (fun k => ?_) j
    simp only [φ,Fin.cases_succ,v]; split_ifs
    · rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ((hv i).trans (by norm_num))
    · norm_num
  · choose A hA happrox using fun q => taylor_at_chord hρ F hF hB q d
    let c (j : Fin (K*d+1)) : ℝ := Fin.cases (0:ℝ) (fun k => (A (center (ix.symm k).1) (ix.symm k).2.val).re) j
    refine ⟨c,fun j => Fin.cases (by norm_num [c]) (fun k => (Complex.abs_re_le_norm _).trans (hA _ _)) j,fun i => ?_⟩
    have hsum : ∑ j, c j*φ j i = ∑ k : Fin d, (A (center (patch i)) k.val).re*(val i)^k.val := by
      rw [Fin.sum_univ_succ]
      simp only [c,φ,Fin.cases_zero,Fin.cases_succ,zero_mul,zero_add,v]
      rw [← Equiv.sum_comp ix]; simp [Fintype.sum_prod_type,mul_ite]
    rw [hsum]
    have hp := happrox (center (patch i)) (node i).val (hpatch i)
    have he := (Complex.abs_re_le_norm _).trans hp
    change |(F (node i).val - ∑ k ∈ range d, A (center (patch i)) k * ((val i:ℝ):ℂ)^k).re| ≤ _ at he
    simp only [Complex.sub_re,Complex.re_sum,←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at he
    exact (Fin.sum_univ_eq_sum_range (fun k : ℕ => (A (center (patch i)) k).re*(val i)^k) d).symm ▸ he

end PredictiveMemory.Cubic
