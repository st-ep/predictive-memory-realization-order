import PredictiveMemory.Model
import Mathlib.Tactic

/-! Passage from the score in Appendix I to an absolute physical tolerance.
Every comparison uses one fixed physical population and one uniform score error. -/

noncomputable section
open scoped NNReal
namespace PredictiveMemory.BPhysical

/-- Uniform accuracy of an unnormalized scalar score on genuine physical inputs. -/
def Approximates {n : ℕ} (P : Ensemble n 1) (Y : Input 1 → ℝ≥0 → ℝ) (D δ : ℝ) : Prop :=
  ∀ u t, |D * output P u t - Y u t| ≤ δ

/-- The physical decoder divides the ideal decoder by the divisor. Both
decoders use exactly the same attainable set and the same one-real message. -/
theorem Approximates.scalarHandoff {n : ℕ} {P : Ensemble n 1}
    {Y : Input 1 → ℝ≥0 → ℝ} {D δ η : ℝ} (h : Approximates P Y D δ) (hD : 0 < D)
    (E : (T : ℝ≥0) → Past 1 T → State 1) (G : State 1 → Input 1 → ℝ≥0 → ℝ)
    (hE : ∀ T a (τ : ℝ), 0 < τ → ∃ κ : ℝ, 0 < κ ∧
      ∀ b, pastDist a b < κ → dist (E T a) (E T b) < τ)
    (hG : ∀ v t, ContinuousOn (fun q => G q v t) (attainable E))
    (hY : ∀ T a v t, |G (E T a) v t - Y (concat T a v) (T+t)| ≤ η) :
    StaticFeasible P ((η + δ) / D) 1 := by
  refine ⟨E, fun q v t => G q v t / D, hE, fun v t => (hG v t).div_const D, ?_⟩
  intro T a v t
  have he := h (concat T a v) (T+t)
  have ht := abs_sub_le (G (E T a) v t) (Y (concat T a v) (T+t))
    (D * output P (concat T a v) (T+t))
  rw [abs_sub_comm (Y _ _)] at ht
  change |G (E T a) v t / D - output P (concat T a v) (T+t)| ≤ _
  rw [div_sub' hD.ne', abs_div, abs_of_pos hD]
  apply (div_le_div_iff_of_pos_right hD).mpr
  exact ht.trans (add_le_add (hY T a v t) he)

/-- Two ideal evaluations lose at most twice the uniform score error. The
observation time is shared, including when the inputs have a common suffix. -/
theorem Approximates.gap {n : ℕ} {P : Ensemble n 1} {Y : Input 1 → ℝ≥0 → ℝ}
    {D δ g : ℝ} (h : Approximates P Y D δ) (hD : 0 < D)
    {u v : Input 1} {t : ℝ≥0} (hY : g ≤ Y u t - Y v t) :
    (g - 2 * δ) / D ≤ output P u t - output P v t := by
  apply (div_le_iff₀ hD).mpr
  nlinarith only [hY, (abs_le.mp (h u t)).1, (abs_le.mp (h v t)).2]

end PredictiveMemory.BPhysical
