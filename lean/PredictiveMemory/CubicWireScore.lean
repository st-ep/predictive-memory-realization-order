import PredictiveMemory.CubicWireDifferences

/-! The time-ordered finite expression realized by the eight-state
cascades after replacement of the internal moments. -/
noncomputable section
open Real Set MeasureTheory
open scoped BigOperators NNReal
namespace PredictiveMemory.CubicExperiment.PhaseGate
open BPhysical ScoreDesign Separated

def armValue {k : ℕ} (hk : 0 < k) (E : Expansion (Fin (2*k+1))) (θ : ℝ)
    (u : Input 1) (b e : ℝ) : ℝ :=
  boxPrice k * ∑ i, E.weight i*(Wires.ofRow hk (E.field i)).replacedValue θ u b e

def wireScore {k S : ℕ} (D : ScoreDesign k S) (P : Fin S → ReturnRows.Table)
    (E : Fin S → Bool → Expansion (Fin (2*k+1))) (θ : ℝ) (u : Input 1) (t : ℝ≥0) : ℝ :=
  ∑ l, LeafError.value D.smoothing D.delay (fun rw tw rr tr =>
    D.span (tw-rw)*D.span (tr-rr)*(P l).eval u (ends rw rr) (ends tw tr) *
      armValue D.depth_pos (E l false) θ u rw tw * armValue D.depth_pos (E l true) θ u rr tr) t

end PredictiveMemory.CubicExperiment.PhaseGate
