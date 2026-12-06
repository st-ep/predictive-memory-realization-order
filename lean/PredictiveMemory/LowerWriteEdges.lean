import PredictiveMemory.LowerWritePaths
import PredictiveMemory.LowerPulseInitial
import PredictiveMemory.LowerPulseBoundaries

/-! Cut values of the augmented writing paths along arbitrary chronological
cells. Consecutive paths agree at every switch, including zero-length cells. -/
noncomputable section
open Set Metric Matrix MeasureTheory
open scoped NNReal
namespace PredictiveMemory.LowerFamily.PulseLift
open LowerPulse

def prefixRow {n k j : ℕ} (hk : 0<k) (ξ : Units n k) (i : Fin (n+1))
    (cs : List (WriteCell j)) (l : ℕ) := runRow hk ξ i (eventsOfCells (cs.take l)) 0

@[simp] theorem prefixRow_zero {n k j : ℕ} (hk : 0<k) (ξ : Units n k) (i : Fin (n+1)) (cs : List (WriteCell j)) :
    prefixRow hk ξ i cs 0 = 0 := by simp [prefixRow,eventsOfCells,runRow,runCharts]

@[simp] theorem prefixRow_end {n k j : ℕ} (hk : 0<k) (ξ : Units n k) (i : Fin (n+1)) (cs : List (WriteCell j)) :
    prefixRow hk ξ i cs cs.length = runRow hk ξ i (eventsOfCells cs) 0 := by simp [prefixRow]

theorem pathOfCell_small {n k j : ℕ} (hk : 0<k) (ξ : Units n k) (i : Fin (n+1)) (cs : List (WriteCell j))
    (l : Fin cs.length) {T : ℝ} (ht : (((cs.map WriteCell.duration).sum:ℝ≥0):ℝ) ≤ T)
    (hd : T<timeRadius n) (hb : T*size n < 1/4) :
    ((cs.get l).duration:ℝ)<timeRadius n ∧ ‖prefixRow hk ξ i cs l.val‖ < (1/2:ℝ)/2 ∧
    (∀ p, (prefixRow hk ξ i cs l.val p).im=0) := by
  have hτ : (cs.get l).duration ≤ (cs.map WriteCell.duration).sum := List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem ..))
  have hpre : (((cs.take l.val).map WriteCell.duration).sum:ℝ≥0) ≤ (cs.map WriteCell.duration).sum := by
    have he := congrArg (fun xs : List (WriteCell j) => (xs.map WriteCell.duration).sum) (List.take_append_drop l.val cs)
    simp only [List.map_append,List.sum_append] at he
    rw [← he]; exact le_add_of_nonneg_right (zero_le _)
  have hz := from_zero_bound hk ξ i (eventsOfCells (cs.take l.val)) (T:=T) (by
    simp only [eventsOfCells,List.map_map,Function.comp_def]
    exact (show (((cs.take l.val).map WriteCell.duration).sum:ℝ) ≤ _ from NNReal.coe_le_coe.mpr hpre).trans ht) hd hb
  exact ⟨((NNReal.coe_le_coe.mpr hτ).trans ht).trans_lt hd,
    hz.1.trans_lt (by linarith),hz.2⟩

theorem pathOfCell_start {n k j : ℕ} (hk : 0<k) (ξ : Units n k) (i : Fin (n+1)) (cs : List (WriteCell j))
    (l : Fin cs.length) {T : ℝ} (ht : (((cs.map WriteCell.duration).sum:ℝ≥0):ℝ) ≤ T)
    (hd : T<timeRadius n) (hb : T*size n < 1/4) :
    pathAt (pathOfCell hk ξ i cs l) 0 = prefixRow hk ξ i cs l.val := by
  have h := pathOfCell_small hk ξ i cs l ht hd hb
  apply (baselineChart hk ξ (basisRow i) (basisRow_bound i) _).path_start _ h.2.1
  exact (Complex.norm_of_nonneg (cs.get l).duration.coe_nonneg).trans_lt h.1

theorem pathOfCell_stop {n k j : ℕ} (hk : 0<k) (ξ : Units n k) (i : Fin (n+1)) (cs : List (WriteCell j))
    (l : Fin cs.length) :
    pathAt (pathOfCell hk ξ i cs l) 1 = prefixRow hk ξ i cs (l.val+1) := by
  simp only [prefixRow,List.take_succ_eq_append_getElem l.isLt,eventsOfCells,List.map_append,
    List.map_singleton,runRow,runCharts,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change pathAt _ 1 = terminal _ _
  funext j
  simp [pathOfCell,cellLabel,pathAt,pathValue,terminal,timeClip,runRow,runCharts,eventsOfCells]

end PredictiveMemory.LowerFamily.PulseLift
