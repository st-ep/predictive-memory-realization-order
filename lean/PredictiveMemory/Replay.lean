import PredictiveMemory.ReplayODE
import PredictiveMemory.ReplayTopology

noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

namespace PredictiveMemory.Replay

/-- Iterate the collisions at *reachable* states. Neither history gets a new
initial condition, and the read suffix has identical sign even on the minus branch. -/
theorem equal_endpoints_of_continuation {d r : ℕ} (hr : r < d) (Z : Predictor r 1) (H : ℝ≥0)
    (hc : WriteEndpointContinuous (d := d) Z H) (hu : CommonContinuation Z) (R : ℕ) :
    ∃ ps : List (WriteSphere d), ps.length = R ∧
      endpoint Z (program H true ps) = endpoint Z (program H false ps) := by
  induction R with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ R ih =>
    obtain ⟨ps, hlen, heq⟩ := ih
    let a := program H true ps ++ [guard H]
    let b := program H false ps ++ [guard H]
    have ht : duration (program H true ps) = duration (program H false ps) := by simp [duration_program]
    have hab : endpoint Z a = endpoint Z b := hu _ _ _ ht heq
    have tab : duration a = duration b := by simp [a,b,ht]
    obtain ⟨p, hp⟩ := antipodal_endpoint hr _ (hc a)
    have hw := hp.trans (hu a b [writeSegment H (-p)] tab hab)
    have tw : duration (a ++ [writeSegment H p]) = duration (b ++ [writeSegment H (-p)]) := by
      simp only [duration_append, duration_cons, duration_nil, add_zero, tab]
      rfl
    have hfinal := hu _ _ [writeSegment H p] tw hw
    refine ⟨p::ps, by simp [hlen], ?_⟩
    simpa [program, a, b, List.append_assoc] using hfinal


/-- Both endpoints are states of the actual autonomous predictor after driving it from rest
with the two programs. The common-guard, common-read and continuity facts now follow from the ODE. -/
theorem equal_endpoints {d r : ℕ} (hr : r < d) (Z : Predictor r 1) (H : ℝ≥0) (hH : 0 < H) (R : ℕ) :
    ∃ ps : List (WriteSphere d), ps.length = R ∧
      endpoint Z (program H true ps) = endpoint Z (program H false ps) :=
  equal_endpoints_of_continuation hr Z H (writeEndpointContinuous Z H hH) (commonContinuation Z) R

end PredictiveMemory.Replay
