import PredictiveMemory.LowerWriteDerivative
import PredictiveMemory.LowerPulseWriterColumn

/-! A physically reachable ball with a continuous section into admissible fixed-cut
pasts, obtained from the signed short-program tests. -/
noncomputable section
open Set Metric Matrix
open scoped NNReal
namespace PredictiveMemory.LowerFamily.PulseLift
open LowerPulse

theorem writable_of_accessScales {n k : ℕ} (hk : 0<k) (ξ₀ : Units n k) {η κ signal : ℝ} {g : ℝ≥0}
    (S : AccessScales n k η κ g signal) (hη : 0<η) (hκ : 0<κ) (oracle : WritingOracle hk ξ₀ η κ g) :
    Nonempty (WritableBall n k hk S.R η) := by
  apply writable_with_columns hk ξ₀ S hη hκ oracle
  intro s W hd ht
  apply transported_of_local_sums hk ξ₀ S.ell_pos s W hd ht
  intro ξ i j
  exact local_column_sum hk ξ i (writeCells S.ell s) (W ξ) j
    (T:=scheduleDuration S.ell s) (by rw [cells_duration]) hd ht

end PredictiveMemory.LowerFamily.PulseLift
