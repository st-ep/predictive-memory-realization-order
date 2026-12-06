import PredictiveMemory.LowerWriteCharts
import PredictiveMemory.LowerWriteOracle

/-! The local rows visited by an adaptive baseline. The same signed charts
used to choose a probe precede the zero-input reserve whose average is used
as a column of the writing Gram matrix. -/
noncomputable section
open Set Metric Filter Matrix
open scoped NNReal Topology
namespace PredictiveMemory.LowerPulse

abbrev ChartEvent := Option Bool × ℝ≥0

def eventsOfCells {j : ℕ} (cs : List (WriteCell j)) : List ChartEvent :=
  cs.map fun c => (c.source.elim some (fun _ => none), c.duration)

def signedEvents (p : SignedProgram) : List ChartEvent := p.map fun e => (some e.1,e.2)

def baselineEvents (ell : ℝ≥0) (s : WritingSchedule) := eventsOfCells (writeCells ell s)

theorem baselineEvents_cons (ell : ℝ≥0) (p : SignedProgram) (s : WritingSchedule) :
    baselineEvents ell (p::s) = baselineEvents ell s ++ signedEvents p ++ [(none,ell)] := by
  simp [baselineEvents,eventsOfCells,writeCells,signedEvents,fixedCells,List.map_map,Function.comp_def,older]
  rintro ⟨t,b|i⟩ _ <;> rfl

theorem events_time (ell : ℝ≥0) (s : WritingSchedule) :
    ((baselineEvents ell s).map Prod.snd).sum = scheduleDuration ell s := by
  simpa [baselineEvents, eventsOfCells, List.map_map,Function.comp_def] using cells_duration ell s

theorem signed_time (p : SignedProgram) : ((signedEvents p).map Prod.snd).sum = programDuration p := by
  simp [signedEvents,programDuration,List.map_map,Function.comp_def]

theorem event_le_time {α : Type*} (cs : List (α × ℝ≥0)) {e} (he : e∈cs) : e.2 ≤ (cs.map Prod.snd).sum :=
  List.single_le_sum (fun _ _ => zero_le _) e.2 (List.mem_map_of_mem he)

theorem runCharts_real {α : Type*} {m : ℕ} {Q : α → Fin m → MvPolynomial (Fin m) ℝ} {R δ B : ℝ}
    (C : ∀c, PulseChart (Q c) R δ B) (hB : 0≤B) (cs : List (α × ℝ≥0)) (x : Fin m → ℂ)
    (hx : ∀i,(x i).im=0) (hτ : ∀e∈cs, (e.2:ℝ)<δ) (hsize : ‖x‖ + ((cs.map Prod.snd).sum:ℝ≥0)*B < R/2) :
    ∀i, ((runCharts C cs x) i).im=0 := by
  induction cs generalizing x with
  | nil => exact hx
  | cons e cs ih =>
    have ex : complexify m (fun i => (x i).re) = x := by
      funext i
      exact Complex.ext rfl (hx i).symm
    simp only [List.map_cons,List.sum_cons,NNReal.coe_add] at hsize
    let y := (C e.1).flow (((e.2:ℝ):ℂ),x)
    have hd := hτ e (List.mem_cons_self ..)
    have htl := mul_nonneg (show 0 ≤ (((cs.map Prod.snd).sum:ℝ≥0):ℝ) from NNReal.coe_nonneg _) hB
    have hx' : ‖x‖ < R/2 := by
      have hp := mul_nonneg (show (0:ℝ) ≤ e.2 from e.2.coe_nonneg) hB
      nlinarith
    have hreal (i) : (y i).im = 0 := by
      have hr := (C e.1).real_path e.2 (fun i => (x i).re) hd (by rwa [ex]) i ⟨1,by simp⟩
      rw [ex] at hr
      exact (congrArg Complex.im hr).symm
    have hs : ‖y-x‖ ≤ (e.2:ℝ)*B := by
      simpa [y,Complex.norm_of_nonneg e.2.2] using
        (C e.1).flow_displacement (z:=((e.2:ℝ):ℂ)) (x:=x) (by simpa [Complex.norm_of_nonneg e.2.2] using hd) hx'
    have hy := norm_add_le (y-x) x
    rw [sub_add_cancel] at hy
    exact ih y hreal (fun a ha => hτ a (List.mem_cons_of_mem _ ha)) (by nlinarith)

end PredictiveMemory.LowerPulse

namespace PredictiveMemory.LowerFamily.PulseLift
open LowerPulse

def runRow {n k : ℕ} (hk : 0<k) (ξ : Units n k) (i : Fin (n+1)) (es : List ChartEvent)
    (x : Coord ℂ (extra n)) :=
  runCharts (baselineChart hk ξ (basisRow i) (basisRow_bound i)) es x

def baselineState {n k : ℕ} (hk : 0<k) (ell : ℝ≥0) (s : WritingSchedule) : RowStarts n k :=
  fun ξ i => runRow hk ξ i (baselineEvents ell s) 0

def beforeReserve {n k : ℕ} (hk : 0<k) (ell : ℝ≥0) (s : WritingSchedule) (p : SignedProgram) :
    RowStarts n k := fun ξ i => runSigned
      (fun b => (writeChart hk ξ (basisRow i) (basisRow_bound i) b).flow) (baselineState hk ell s ξ i) p

def reservePath {n k : ℕ} (hk : 0<k) (ell : ℝ≥0) (s : WritingSchedule) (p : SignedProgram)
    (ξ : Units n k) (i : Fin (n+1)) : PathState (extra n+1) :=
  (baselineChart hk ξ (basisRow i) (basisRow_bound i) none).path (((ell:ℝ):ℂ),beforeReserve hk ell s p ξ i)

def writingTrace {n k : ℕ} (hk : 0<k) (ξ₀ : Units n k) (ell : ℝ≥0)
    (s : WritingSchedule) (p : SignedProgram) (t : ℝ) : Joint n k := fun j =>
  let ξ := selectedUnit ξ₀ j
  let i := selectedCoord n k j
  (rowObservable ξ (basisRow i) (pathAt (reservePath hk ell s p ξ i) (t/ell))).re

theorem beforeReserve_eq {n k : ℕ} (hk : 0<k) (ell : ℝ≥0) (s : WritingSchedule) (p : SignedProgram)
    (ξ : Units n k) (i : Fin (n+1)) : beforeReserve hk ell s p ξ i =
    runRow hk ξ i (baselineEvents ell s ++ signedEvents p) 0 := by
  simp only [runRow,runCharts,List.foldl_append,signedEvents,List.foldl_map,beforeReserve,runSigned,baselineState]
  rfl

theorem baseline_cons {n k : ℕ} (hk : 0<k) (ell : ℝ≥0) (s : WritingSchedule) (p : SignedProgram)
    (ξ : Units n k) (i : Fin (n+1)) : baselineState hk ell (p::s) ξ i = terminal _ (reservePath hk ell s p ξ i) := by
  simp only [baselineState,baselineEvents_cons,runRow,runCharts,List.foldl_append,List.foldl_cons,List.foldl_nil,
    reservePath,beforeReserve_eq]
  rfl

theorem from_zero_bound {n k : ℕ} (hk : 0<k) (ξ : Units n k) (i : Fin (n+1)) (es : List ChartEvent)
    {T : ℝ} (ht : ((es.map Prod.snd).sum:ℝ≥0) ≤ T) (hT : T < timeRadius n) (hS : T*size n<1/4) :
    ‖runRow hk ξ i es 0‖ ≤ T*size n ∧ ∀j, (runRow hk ξ i es 0 j).im=0 := by
  have hτ (e : ChartEvent) (he : e∈es) : (e.2:ℝ)<timeRadius n :=
    lt_of_le_of_lt ((show (e.2:ℝ) ≤ ((es.map Prod.snd).sum:ℝ≥0) from event_le_time es he).trans ht) hT
  let C := baselineChart hk ξ (basisRow i) (basisRow_bound i)
  have hb := mul_le_mul_of_nonneg_right ht (size_pos n).le
  have hs : ‖(0:Coord ℂ (extra n))‖ + (((es.map Prod.snd).sum:ℝ≥0):ℝ)*size n < (1/2)/2 := by
    rw [norm_zero,zero_add]; linarith
  refine ⟨?_,runCharts_real C (size_pos n).le es 0 (by simp) hτ hs⟩
  simpa [runRow,C] using (runCharts_bound C (size_pos n).le es 0 hτ hs).trans hb

end PredictiveMemory.LowerFamily.PulseLift
