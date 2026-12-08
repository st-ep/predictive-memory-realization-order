import PredictiveMemory.Consequences
import Mathlib.Tactic

/-! Readout scaling in Section 2. Only the scalar observations change. -/

noncomputable section
open scoped BigOperators NNReal
namespace PredictiveMemory

def NormalizedUnit.scaleReadout {n m : ℕ} (U : NormalizedUnit n m) (c : ℝ)
    (hc : |c| ≤ 1) : NormalizedUnit n m where
  toUnitLaw := { U.toUnitLaw with readout := fun x => c * U.readout x }
  readout_holo := by
    obtain ⟨F, hF, hbound, heq⟩ := U.readout_holo
    refine ⟨fun z => (c : ℂ) * F z, differentiableOn_const _ |>.mul hF, ?_, ?_⟩
    · intro z hz
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans (by simpa using hbound z hz)
    · intro x hx
      simp [heq x hx]
  readout_rest := by simp [U.readout_rest]
  drift_holo := U.drift_holo
  actuator_holo := U.actuator_holo
  drift_rest := U.drift_rest
  trajectory := U.trajectory
  initial := U.initial
  solves := U.solves
  invariant := U.invariant
  contracts := U.contracts

def Ensemble.scaleReadout {n m : ℕ} (P : Ensemble n m) (c : ℝ) (hc : |c| ≤ 1) :
    Ensemble n m :=
  { P with unit := fun i => (P.unit i).scaleReadout c hc }

@[simp] theorem output_scaleReadout {n m : ℕ} (P : Ensemble n m) (c : ℝ) (hc : |c| ≤ 1)
    (u : Input m) (t : ℝ≥0) : output (P.scaleReadout c hc) u t = c * output P u t := by
  simp only [output, Ensemble.scaleReadout, NormalizedUnit.scaleReadout, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem scale_feasible {n k m : ℕ} {P : Ensemble n m} {Q : Ensemble k m}
    {c : ℝ} (hc : 0 ≤ c) (heq : ∀ u t, output Q u t = c * output P u t)
    (ε : ℝ) :
    (∀ s, StaticFeasible P ε s → StaticFeasible Q (c * ε) s) ∧
    (∀ r, OnlineFeasible P ε r → OnlineFeasible Q (c * ε) r) := by
  constructor
  · rintro s ⟨E, D, hE, hD, h⟩
    refine ⟨E, fun q v t => c * D q v t, hE, fun v t => continuousOn_const.mul (hD v t), ?_⟩
    intro T a v t
    simpa only [cutOutput, heq, ← mul_sub, abs_mul, abs_of_nonneg hc] using
      (show |c * D (E T a) v t - c * cutOutput P T a v t| ≤ c * ε by
        rw [← mul_sub, abs_mul, abs_of_nonneg hc]
        exact mul_le_mul_of_nonneg_left (h T a v t) hc)
  · rintro r ⟨Z, h⟩
    refine ⟨{ Z with readout := fun z => c * Z.readout z,
                     continuous_readout := continuous_const.mul Z.continuous_readout }, ?_⟩
    intro u t
    change |c * Z.readout (Z.trajectory u t) - output Q u t| ≤ c * ε
    rw [heq, ← mul_sub, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (h u t) hc

/-- Both feasible-dimension sets coincide at proportionally scaled tolerances.
This also applies when the state dimensions differ and the output maps agree. -/
theorem orders_of_scaled_output {n k m : ℕ} {P : Ensemble n m} {Q : Ensemble k m}
    {c : ℝ} (hc : 0 < c) (heq : ∀ u t, output Q u t = c * output P u t)
    (ε : ℝ) :
    staticOrder Q (c * ε) = staticOrder P ε ∧ onlineOrder Q (c * ε) = onlineOrder P ε := by
  have hf := scale_feasible hc.le heq ε
  have hinv (u t) : output P u t = c⁻¹ * output Q u t := by
    rw [heq, inv_mul_cancel_left₀ hc.ne']
  have hb := scale_feasible (inv_pos.mpr hc).le hinv (c * ε)
  rw [inv_mul_cancel_left₀ hc.ne'] at hb
  exact ⟨congrArg memoryOrder (funext fun s => propext ⟨hb.1 s, hf.1 s⟩),
    congrArg memoryOrder (funext fun r => propext ⟨hb.2 r, hf.2 r⟩)⟩

theorem orders_scaleReadout {n m : ℕ} (P : Ensemble n m) {c : ℝ} (hc : 0 < c)
    (hc₁ : |c| ≤ 1) (ε : ℝ) :
    staticOrder (P.scaleReadout c hc₁) (c * ε) = staticOrder P ε ∧
    onlineOrder (P.scaleReadout c hc₁) (c * ε) = onlineOrder P ε :=
  orders_of_scaled_output hc (output_scaleReadout P c hc₁) ε

end PredictiveMemory
