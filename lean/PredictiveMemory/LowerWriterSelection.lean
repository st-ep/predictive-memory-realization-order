import PredictiveMemory.LowerWriteBaseline

/-! The short, pointwise writing test at the end of a common signed program
persists through a real positive-length reserve and terminates with a frame. -/
noncomputable section
open Set Metric Filter Matrix MeasureTheory
open scoped NNReal Topology
namespace PredictiveMemory.LowerFamily.PulseLift
open LowerPulse

private theorem before_bound {n k : ℕ} (hk : 0<k) (ell : ℝ≥0) (s : WritingSchedule)
    (p : SignedProgram) (ξ : Units n k) (i : Fin (n+1)) {T : ℝ}
    (ht : (scheduleDuration ell s:ℝ)+programDuration p ≤ T) (hT : T<timeRadius n)
    (hS : T*size n<1/4) : ‖beforeReserve hk ell s p ξ i‖ ≤
      ((scheduleDuration ell s:ℝ)+programDuration p)*size n := by
  rw [beforeReserve_eq]
  have hb := from_zero_bound hk ξ i (baselineEvents ell s++signedEvents p) (le_refl _)
  simp only [List.map_append,List.sum_append,events_time,signed_time,NNReal.coe_add] at hb
  exact (hb (ht.trans_lt hT) ((mul_le_mul_of_nonneg_right ht (size_pos n).le).trans_lt hS)).1

theorem trace_probe {n k : ℕ} (hk : 0<k) (ξ₀ : Units n k) (ell : ℝ≥0) (s : WritingSchedule)
    (p : SignedProgram) {T : ℝ} (ht : (scheduleDuration ell s:ℝ)+programDuration p+ell ≤ T)
    (hT : T<timeRadius n) (hS : T*size n<1/4) :
    (writingTrace hk ξ₀ ell s p 0 = fun j => writeSample hk (selectedUnit ξ₀ j) (selectedCoord n k j)
      (baselineState hk ell s (selectedUnit ξ₀ j) (selectedCoord n k j)) p) ∧
    (∀i, IntervalIntegrable (fun t => writingTrace hk ξ₀ ell s p t i) volume 0 ell) ∧
    (∀ t∈Icc (0:ℝ) ell, ∀i, |writingTrace hk ξ₀ ell s p t i| ≤ 2*(n+1:ℝ)) ∧
    (∀ t∈Icc (0:ℝ) ell, ∀i, |writingTrace hk ξ₀ ell s p t i-writingTrace hk ξ₀ ell s p 0 i| ≤
      (8*(n+1:ℝ)*size n)*ell) := by
  have h0 := (scheduleDuration ell s).coe_nonneg
  have hp := (programDuration p).coe_nonneg
  have hell : (ell:ℝ)<timeRadius n := by linarith
  have hbefore := before_bound hk ell s p (T:=T) (ht:=by linarith [ell.coe_nonneg]) (hT:=hT) (hS:=hS)
  let x := beforeReserve (n:=n) hk ell s p
  let Y := reservePath (n:=n) hk ell s p
  have hx (ξ i) : ‖x ξ i‖ < (1/2)/2 := by
    apply (hbefore ξ i).trans_lt
    have h := mul_le_mul_of_nonneg_right ht (size_pos n).le
    nlinarith [mul_nonneg ell.coe_nonneg (size_pos n).le]
  have hd (ξ i) (r : ℝ) : ‖pathAt (Y ξ i) r - x ξ i‖ ≤ (ell:ℝ)*size n := by
    have h := (baselineChart hk ξ (basisRow i) (basisRow_bound i) none).displacement (ell:ℝ) (x ξ i)
      ((Complex.norm_of_nonneg ell.2).trans_lt hell) (hx ξ i)
    exact (norm_pathValue (Y ξ i-constantPath _ (x ξ i)) (timeClip r)).trans (h.trans_eq (congrArg (fun z : ℝ => z*size n) (Complex.norm_of_nonneg ell.2)))
  have hy (ξ i) (r : ℝ) : ‖pathAt (Y ξ i) r‖ ≤ 1/2 := by
    have hh := norm_add_le (pathAt (Y ξ i) r - x ξ i) (x ξ i)
    rw [sub_add_cancel] at hh
    have h := mul_le_mul_of_nonneg_right ht (size_pos n).le
    nlinarith only [hh,hd ξ i r,hbefore ξ i,h,hS]
  have start (ξ i) : pathAt (Y ξ i) 0 = x ξ i := by
    funext j
    have h := (baselineChart hk ξ (basisRow i) (basisRow_bound i) none).integral (ell:ℝ) (x ξ i)
      ((Complex.norm_of_nonneg ell.2).trans_lt hell) (hx ξ i) j ⟨0,by simp⟩
    simpa [Y,reservePath,pathAt,pathValue,timeClip,x] using h
  have init : writingTrace hk ξ₀ ell s p 0 = fun j => writeSample hk (selectedUnit ξ₀ j) (selectedCoord n k j)
      (baselineState hk ell s (selectedUnit ξ₀ j) (selectedCoord n k j)) p := by
    funext j
    change (rowObservable _ _ (pathAt (Y _ _) (0/ell))).re = _
    rw [zero_div,start]
    rfl
  refine ⟨init,?_,?_,?_⟩
  · intro i
    let f := rowObservable (selectedUnit ξ₀ i) (basisRow (selectedCoord n k i))
    have hf : Continuous f := (continuous_iff_continuousAt.mpr fun z => (hasFDeriv_poly _ z).continuousAt)
    exact (Complex.continuous_re.comp (hf.comp ((continuous_pathAt _).comp (continuous_id.div_const _)))).intervalIntegrable _ _
  · intro t _ j
    apply (Complex.abs_re_le_norm _).trans
    exact observable_bound hk _ _ (basisRow_bound _) ((hy _ _ (t/ell)).trans (by norm_num))
  · intro t _ j
    change |(rowObservable _ _ (pathAt (Y _ _) (t/ell))).re - (rowObservable _ _ (pathAt (Y _ _) (0/ell))).re| ≤ _
    rw [zero_div,start]
    let ξ := selectedUnit ξ₀ j
    let i := selectedCoord n k j
    have hi := (observable_lip hk ξ (basisRow i) (basisRow_bound i)).dist_le_mul
      (pathAt (Y ξ i) (t/ell)) (mem_closedBall_zero_iff.mpr (hy ..)) (x ξ i) (mem_closedBall_zero_iff.mpr (by linarith [hx ξ i]))
    rw [dist_eq_norm,dist_eq_norm] at hi
    rw [← Complex.sub_re]
    apply (Complex.abs_re_le_norm _).trans
    apply hi.trans
    change 8*(n+1:ℝ)*_ ≤ _
    exact (mul_le_mul_of_nonneg_left (hd ξ i (t/ell)) (by positivity)).trans_eq (by ring)

end PredictiveMemory.LowerFamily.PulseLift
