import PredictiveMemory.LowerWritePaths
import PredictiveMemory.LowerWriteSelected
import PredictiveMemory.LowerReserveIndex

/-! The time-normalized variational integral on the unique indexed reserve
equals the physical-time average used by the selected Gram frame. -/
noncomputable section
open Set Metric Matrix MeasureTheory
open scoped NNReal
namespace PredictiveMemory.LowerFamily.PulseLift
open LowerPulse

def reserveIntegral {n k : ℕ} (hk : 0<k) (ξ : Units n k) (i : Fin (n+1)) (ell : ℝ≥0)
    (es : List ChartEvent) : ℝ :=
  ∫ t in (0:ℝ)..1, (rowObservable ξ (basisRow i) (pathAt
    ((baselineChart hk ξ (basisRow i) (basisRow_bound i) none).path
      (((ell:ℝ):ℂ),runRow hk ξ i es 0)) t)).re

theorem average_eq_prefix {n k : ℕ} (hk : 0<k) (ξ₀ : Units n k) {ell : ℝ≥0} (hℓ : 0<ell)
    (s : WritingSchedule) (p : SignedProgram) (a : Fin (N n k+n)) :
    actualRows hk ξ₀ ell s p a = reserveIntegral hk (selectedUnit ξ₀ a)
      (selectedCoord n k a) ell (baselineEvents ell s ++ signedEvents p) := by
  let ξ := selectedUnit ξ₀ a
  let i := selectedCoord n k a
  let f := fun t => (rowObservable ξ (basisRow i) (pathAt (reservePath hk ell s p ξ i) t)).re
  change (ell:ℝ)⁻¹ * (∫ t in (0:ℝ)..ell, f (t/ell)) = _
  have hr : (ell:ℝ)≠0 := ne_of_gt hℓ
  rw [intervalIntegral.integral_comp_div f hr,zero_div,div_self hr,smul_eq_mul,← mul_assoc,inv_mul_cancel₀ hr,one_mul]
  simp only [f,reservePath,beforeReserve_eq,reserveIntegral,ξ,i]

theorem duration_of_reserve {ell : ℝ≥0} (s : WritingSchedule) (j : Fin s.length)
    {c : WriteCell s.length} (hc : c∈writeCells ell s) (hj : c.source = Sum.inr j) : c.duration=ell := by
  obtain ⟨l,r,hs,_,hn⟩ := reserve_split ell s j
  rw [hs,List.mem_append,List.mem_cons] at hc
  rcases hc with hc|he|hc
  · exact (hn c (List.mem_append_left _ hc) hj).elim
  · rw [he]
  · exact (hn c (List.mem_append_right _ hc) hj).elim

theorem reserve_column_sum {n k : ℕ} (hk : 0<k) (ξ₀ : Units n k) {ell : ℝ≥0} (hℓ : 0<ell)
    (s : WritingSchedule) (j : Fin s.length) (a : Fin (N n k+n)) :
    let cs := writeCells ell s
    (∑ l : Fin cs.length, if (cs.get l).source = Sum.inr j then
      ((cs.get l).duration:ℝ) * ∫ t in (0:ℝ)..1, (rowObservable (selectedUnit ξ₀ a)
        (basisRow (selectedCoord n k a)) (pathAt (pathOfCell hk (selectedUnit ξ₀ a)
          (selectedCoord n k a) cs l) t)).re else 0) =
      (ell:ℝ)*((frameRows (actualRows hk ξ₀ ell) s)[j.val]'(by rw [frameRows_length]; exact j.isLt)) a := by
  dsimp only; rw [frameRows_get,average_eq_prefix hk ξ₀ hℓ]
  let cs := writeCells ell s
  let w := reserveIntegral hk (selectedUnit ξ₀ a) (selectedCoord n k a) ell
  refine Eq.trans ?_ (reserve_prefix_sum ell s j w)
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : (cs.get l).source = Sum.inr j
  · simp only [cs] at h
    have h' : (writeCells ell s)[l].source = Sum.inr j := h
    rw [if_pos h, if_pos h']
    apply congrArg (fun r : ℝ => ((cs.get l).duration:ℝ)*r)
    have hd := duration_of_reserve s j (List.get_mem ..) h
    have hlabel : cellLabel ((writeCells ell s).get l) = none :=
      congrArg (Sum.elim some (fun _ => none)) h
    let ξ := selectedUnit ξ₀ a
    let i := selectedCoord n k a
    let z := runRow hk ξ i (eventsOfCells (cs.take l.val)) 0
    let f := fun (e : Option Bool) (d : ℝ≥0) => ∫ t in (0:ℝ)..1,
      (rowObservable ξ (basisRow i) (pathAt ((baselineChart hk ξ (basisRow i) (basisRow_bound i) e).path
        (((d:ℝ):ℂ),z)) t)).re
    exact congrArg₂ f hlabel hd
  · exact (if_neg h).trans (if_neg h).symm

end PredictiveMemory.LowerFamily.PulseLift
