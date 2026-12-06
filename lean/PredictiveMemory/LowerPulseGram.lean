import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! Passage from the writing Gramian estimate to the bounded right inverse
needed for the pulse endpoint theorem. -/

noncomputable section
open ContinuousLinearMap
namespace PredictiveMemory.LowerPulse

/-- A row singular-value bound on the writing derivative gives a right inverse
with the reciprocal operator bound, including rectangular amplitude spaces. -/
theorem rightInverse_of_adjoint_lower {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
    (G : E →L[ℝ] V) {σ : ℝ} (hσ : 0 < σ)
    (hlower : ∀ v, σ*‖v‖ ≤ ‖G.adjoint v‖) :
    ∃ S : V →L[ℝ] E, (∀ q, G (S q) = q) ∧ ‖S‖ ≤ 1/σ := by
  let A := G.comp G.adjoint
  have hgram (v : V) : ‖G.adjoint v‖^2 = inner ℝ (A v) v := by
    simpa [A] using G.adjoint.apply_norm_sq_eq_inner_adjoint_left v
  have hker (v : V) (hv : A v = 0) : v = 0 := by
    have h := hgram v
    rw [hv,inner_zero_left] at h
    have hzero : ‖G.adjoint v‖ = 0 := by nlinarith
    have hh := hlower v
    rw [hzero] at hh
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hh hσ) (norm_nonneg _))
  have hinj : Function.Injective A := by
    intro x y h
    exact sub_eq_zero.mp (hker (x-y) (by rw [map_sub,h,sub_self]))
  let equiv := LinearEquiv.ofBijective A.toLinearMap ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩
  let H := equiv.symm.toContinuousLinearMap
  have hAH (q : V) : A (H q) = q := equiv.apply_symm_apply q
  let S := G.adjoint.comp H
  refine ⟨S,hAH, S.opNorm_le_bound (by positivity) (fun q => ?_)⟩
  have hc : ‖S q‖^2 ≤ ‖q‖*‖H q‖ := calc
    _ = inner ℝ (A (H q)) (H q) := hgram (H q)
    _ ≤ _ := by rw [hAH]; exact real_inner_le_norm _ _
  have hq : ‖H q‖ ≤ ‖S q‖ / σ := (le_div_iff₀ hσ).2 (by rw [mul_comm]; exact hlower _)
  have hsq := hc.trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
  by_cases hz : ‖S q‖ = 0
  · rw [hz]; positivity
  · have hpos : 0 < ‖S q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have hh : ‖S q‖ * ‖S q‖ ≤ (1/σ * ‖q‖) * ‖S q‖ := by
      convert hsq using 1 <;> ring
    exact le_of_mul_le_mul_right hh hpos
end PredictiveMemory.LowerPulse
