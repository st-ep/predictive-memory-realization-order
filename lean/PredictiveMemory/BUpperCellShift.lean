import PredictiveMemory.BUpperProgramScale
import PredictiveMemory.BUpperPrestart
import PredictiveMemory.BUpperHistoryRows

/-! Match the within-cell physical experiment and its earliest-time word
measures to the recorder driven by a single arriving measurable input. -/
noncomputable section
open Set MeasureTheory Metric
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

theorem append_current {m : ℕ} (u : Input m) (a d : ℝ≥0) :
    appendBlock (currentHistory u a) ⟨d,Upper.shiftInput u a⟩ = currentHistory u (a+d) := by
  simp only [appendBlock,currentHistory,Upper.concat_shift]

theorem cellState_current {n : ℕ} (P : Ensemble n 1) (u : Input 1) (a d : ℝ≥0) (s : ℝ) (hs : s ∈ Icc (0:ℝ) d) :
    cellState P (jointReached P (currentHistory u a)) (Upper.shiftInput u a) d s =
      jointReached P (currentHistory u (a+⟨s,hs.1⟩)) := by
  rw [←append_current u a ⟨s,hs.1⟩]
  funext i
  rw [jointReached_append]
  apply Subtype.ext
  exact congrArg (fun r : Icc (0:ℝ) d => (P.unit i).trajectory (jointReached P (currentHistory u a) i).val
    (jointReached P (currentHistory u a) i).2 (Upper.shiftInput u a) r.val) (projIcc_of_mem d.2 hs)

theorem test_current_cell {n : ℕ} (P : Ensemble n 1) (u : Input 1) (a d : ℝ≥0) (s : ℝ) (hs : s ∈ Icc (0:ℝ) d)
    (τ : Observation 1) : jointTest P (cellState P (jointReached P (currentHistory u a)) (Upper.shiftInput u a) d s) τ =
      test P τ (currentHistory u (a+⟨s,hs.1⟩)) := by rw [cellState_current P u a d s hs,jointTest_reached]

theorem wordMoment_shift (u : Input 1) (a : ℝ) (M : ℝ → ℝ) (w : List (Fin 3)) {s : ℝ} (hs : 0 ≤ s) :
    wordMoment (inputRep (Upper.shiftInput u a)) (fun t => M (a+t)) 0 w s = wordMoment (inputRep u) M a w (a+s) := by
  rw [show Upper.shiftInput u a = inputOf (Upper.shiftRaw u a) from rfl,
    wordMoment_input_rep (Upper.shiftRaw u a) _ w s hs]
  have hu : rescaledRaw (inputRep u) a 1 = Upper.shiftRaw u a := by
    apply Subtype.ext
    funext t
    simp [rescaledRaw,Upper.shiftRaw]
  have e := wordMoment_rescale_source (inputRep u) M a 1 w s
  simp only [one_mul,one_pow,hu,add_comm _ a] at e
  exact e.symm

theorem integratedAtoms_shift {N : ℕ} (u : Input 1) (a : ℝ) (p : ℝ → State N)
    (w : List (Fin 3)) {s : ℝ} (hs : 0 ≤ s) :
    integratedAtoms (inputRep (Upper.shiftInput u a)) (fun t => p (a+t)) 0 w s =
      integratedAtoms (inputRep u) p a w (a+s) := by
  funext i
  exact wordMoment_shift u a (fun t => p t i) w hs

end PredictiveMemory.Cubic
