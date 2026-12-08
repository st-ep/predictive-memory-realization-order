import PredictiveMemory.BUpperClockReadout
import PredictiveMemory.BUpperObservedCell

/-! The fixed test-output map of each running bank, evaluated entirely
from the clock wires and the supplied register vector. -/
noncomputable section
open Set Metric
open scoped NNReal Topology
namespace PredictiveMemory.Cubic
variable {n q B D : ℕ} {P : Ensemble n 1} {δ h W σ : ℝ} {T : ℝ≥0} {a b : Past 1 T}
  {lib : ChordLibrary P δ a b} {feat : WindowFeatures lib D} {bank : PulseBank}

theorem WindowFeatures.weight_moment_bound (feat : WindowFeatures lib D) (z : State lib.J) (k : Fin D) :
    |momentTable feat.feature (lib.weights z) k| ≤ 1 :=
  feedback_moment_bound lib feat.feature feat.bounded z k

theorem WindowFeatures.rest_moment_bound (feat : WindowFeatures lib D) (k : Fin D) :
    |momentTable feat.feature (lib.exactWeights restHistory) k| ≤ 1 :=
  feat.weight_moment_bound _ k

namespace Schedule.Grid
variable (G : Grid B) (K F : ℝ) (S : WindowTables (B:=B) (q:=q) feat bank h W σ)

def clockBank (j : Fin 3) (p : ClockRegisters q B D) : State lib.J := fun i =>
  S.laws.bankValue P B restHistory S.summary.law S.summary.regular j (lib.query i)
    (fun c => G.clockDuration K F j c p.1,p.2)

theorem clockBank_regular (j : Fin 3) : LocallyLipschitz (G.clockBank K F S j) := by
  apply locallyLipschitz_fin; intro i
  exact (S.laws.bankValue_regular P B restHistory S.summary.law S.summary.regular j (lib.query i)).comp
    ((regular_array _ (fun c => (G.clockDuration_regular K F j c).comp LipschitzWith.prod_fst.locallyLipschitz)).prodMk
      LipschitzWith.prod_snd.locallyLipschitz)

theorem clockBank_time (j : Fin 3) (t : ℝ) (x : State (registerCount q B D)) (i : Fin lib.J) :
    G.clockBank K F S j (G.clockPhase K F t,x) i =
      S.laws.bankValue P B restHistory S.summary.law S.summary.regular j (lib.query i) (fun c => G.duration j c t,x) := by
  simp only [clockBank,G.clockDuration_time]

end Schedule.Grid
end PredictiveMemory.Cubic
