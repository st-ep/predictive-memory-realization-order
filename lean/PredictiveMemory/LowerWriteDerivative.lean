import PredictiveMemory.LowerWriteAssembly
import PredictiveMemory.LowerWriteColumnSum
import PredictiveMemory.LowerWriteEdges
import PredictiveMemory.LowerPulseWriteMode
import PredictiveMemory.LowerPulseWriterTangent

/-! Read the complex local first variations in physical coordinates and
transport them by the sparse joint inverse at the reached endpoint. -/
noncomputable section
open Set Metric Matrix MeasureTheory
open scoped NNReal
namespace PredictiveMemory.LowerFamily.PulseLift
open LowerPulse

theorem rowPair_real {n : ℕ} (b : State (n+1)) (z : Coord ℂ (extra n)) (v : Coord ℂ n)
    (hre : ∀ j, (z j).im=0) :
    (rowPair b z v).re = (fun j => b j + (z (ySlot j)).re) ⬝ᵥ (stateRe _ v) := by
  simp only [rowPair,dotProduct,Complex.re_sum,Complex.mul_re,Complex.add_re,Complex.ofReal_re,
    Complex.add_im,Complex.ofReal_im,hre,zero_add,zero_mul,sub_zero]
  rfl

theorem transported_of_local_sums {n k : ℕ} (hk : 0<k) (ξ₀ : Units n k) {ell : ℝ≥0} (hℓ : 0<ell)
    (s : WritingSchedule) (W : ∀ ξ : Units n k, LocalWriter ξ (writeCells ell s))
    (hd : (scheduleDuration ell s:ℝ)<timeRadius n) (ht : (scheduleDuration ell s:ℝ)*size n<1/4)
    (hs : ∀ (ξ : Units n k) (i : Fin (n+1)) (j : Fin s.length),
      let cs := writeCells ell s
      (rowPair (basisRow i) (prefixRow hk ξ i cs cs.length)
        (scheduleEnd _ _ ((W ξ).tangent (embedAmplitude _ (EuclideanSpace.single j 1))))).re =
        ∑ l : Fin cs.length, if (cs.get l).source = Sum.inr j then
          ((cs.get l).duration:ℝ)*∫ t in (0:ℝ)..1, (rowObservable ξ (basisRow i)
            (pathAt (pathOfCell hk ξ i cs l) t)).re else 0) :
    transported n k (hk:=hk) ξ₀ ell s W := by
  intro j a
  let ξ := selectedUnit ξ₀ a
  let i := selectedCoord n k a
  let cs := writeCells ell s
  let z := baselineState hk ell s ξ i
  have hreal := (from_zero_bound hk ξ i (baselineEvents ell s) (T:=scheduleDuration ell s)
    (by rw [events_time]) hd ht).2
  have h := hs ξ i j
  simp only [prefixRow_end] at h
  have hh := realWriter_local_derivative hk ell s W ξ hd (by linarith) (EuclideanSpace.single j 1)
  rw [sparse_apply]
  change endpointRows hk ell s ξ i ⬝ᵥ jointLocal _ ξ = _
  rw [hh]
  change (fun j => basisRow i j + (z (ySlot j)).re) ⬝ᵥ _ = _
  apply (rowPair_real (basisRow i) z _ hreal).symm.trans
  exact h.trans (reserve_column_sum hk ξ₀ hℓ s j a)

end PredictiveMemory.LowerFamily.PulseLift
