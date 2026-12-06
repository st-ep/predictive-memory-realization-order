import PredictiveMemory.LowerPulseWriterCuts
import PredictiveMemory.LowerPulseWriteBase

/-! The local column of a reserved real amplitude is its transported time
average along the same physical signed-and-reserved history. -/

noncomputable section
open Set Metric Filter Matrix MeasureTheory
open scoped NNReal Topology
namespace PredictiveMemory.LowerFamily.PulseLift
open LowerPulse

theorem local_column_sum {n k j : ℕ} (hk : 0<k) (ξ : Units n k) (i : Fin (n+1))
    (cs : List (WriteCell j)) (W : LocalWriter ξ cs) (p : Fin j) {T : ℝ}
    (hT : (((cs.map WriteCell.duration).sum:ℝ≥0):ℝ) ≤ T) (hd : T<timeRadius n) (hS : T*size n<1/4) :
    (rowPair (basisRow i) (prefixRow hk ξ i cs cs.length)
      (scheduleEnd _ _ (W.tangent (embedAmplitude _ (EuclideanSpace.single p 1))))).re =
      ∑ l : Fin cs.length, if (cs.get l).source = Sum.inr p then ((cs.get l).duration:ℝ) *
        ∫ t in (0:ℝ)..1, (rowObservable ξ (basisRow i) (pathAt (pathOfCell hk ξ i cs l) t)).re else 0 :=
  local_column_sum_of_projection hk ξ i cs W p hT hd hS (base_projection_of_pathOfCell hk ξ i cs W hT hd hS)

end PredictiveMemory.LowerFamily.PulseLift
