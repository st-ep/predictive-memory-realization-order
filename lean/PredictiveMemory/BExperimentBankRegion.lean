import PredictiveMemory.BExperimentBankClassification
import PredictiveMemory.BExperimentBankPairMass
import PredictiveMemory.BExperimentBankLags
import PredictiveMemory.BExperimentBankMatched

/-! Slot rectangles and their absolute clock boundaries. A single selected
array index determines exactly one matched write/read core at each leaf. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped NNReal BigOperators
namespace PredictiveMemory.CubicExperiment.Calendar.Schedule
open Replay ScoreDesign
variable {k S J : ℕ} {D : ScoreDesign k S}

def region (g : Schedule D J) (b i e j : ℕ) : Set (Times k) :=
  within k (g.start b i false) ×ˢ within k (g.start e j true)

theorem region_meas (g : Schedule D J) (b i e j : ℕ) : MeasurableSet (g.region b i e j) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem region_unique (g : Schedule D J) {R : ℕ} (hH : 0 < (g.H:ℝ)) (b b' e e' : Fin R) (i i' j j' : Fin J) {x : Times k}
    (hx : x ∈ g.region b i e j) (hy : x ∈ g.region b' i' e' j') :
    b=b' ∧ i=i' ∧ e=e' ∧ j=j' := by
  have hw := (within_iff ..).mp hx.1 0
  have hw' := (within_iff ..).mp hy.1 0
  have hr := (within_iff ..).mp hx.2 0
  have hr' := (within_iff ..).mp hy.2 0
  simp only [start,Bool.false_eq_true,if_false,add_zero,if_true] at hw hw' hr hr'
  rw [show x.2 0-(slotTime J g.P g.H e j+g.H)=(x.2 0-g.H)-slotTime J g.P g.H e j by ring] at hr
  rw [show x.2 0-(slotTime J g.P g.H e' j'+g.H)=(x.2 0-g.H)-slotTime J g.P g.H e' j' by ring] at hr'
  have h := unique_clock_slot g.period hH b b' i i' hw hw'
  exact ⟨h.1,h.2,unique_clock_slot g.period hH e e' j j' hr hr'⟩

theorem region_terminal_strips (g : Schedule D J) (b i e j : ℕ) :
    g.region b i e j ⊆ terminalStrip k (g.start b i false) (g.start b i false+4) ×ˢ
      terminalStrip k (g.start e j true) (g.start e j true+4) := by
  intro x hx
  have h (x : ArmTimes k) (a : ℝ) (hx : x ∈ within k a) : atLabel x (2*k) ∈ Icc a (a+4) :=
    ⟨hx.1 _,hx.2 _⟩
  exact ⟨h _ _ hx.1,h _ _ hx.2⟩

def diagonalBox (g : Schedule D J) (l : Fin S) (b i : ℕ) : Set (Times k) :=
  D.pairBox l (g.start b i false) (g.start b i true)

theorem diagonalBox_meas (g : Schedule D J) (l : Fin S) (b i : ℕ) : MeasurableSet (g.diagonalBox l b i) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem core_within (g : Schedule D J) (l : Fin S) (start : ℝ) (read : Bool) :
    D.clockBox l start (lane read) ⊆ within k start := by
  intro x hx
  apply (within_iff ..).mpr
  intro q
  exact ((g.settings read).toLaneSettings.core_sample l (fun _ => 0) (by simp)
    (D.clock_core_position l start (g.settings read).lane_pos (i:=q) (t:=x q) ⟨hx.1 q,hx.2 q⟩)).1

theorem diagonalBox_region (g : Schedule D J) (l : Fin S) (b i : ℕ) : g.diagonalBox l b i ⊆ g.region b i b i :=
  fun _ hx => ⟨g.core_within l _ false hx.1,g.core_within l _ true hx.2⟩

theorem diagonalBox_domain (g : Schedule D J) {R : ℕ} (l : Fin S) (b : Fin R) (i : Fin J)
    (hgeom : TreeGeometry D l g.margin) :
    g.diagonalBox l b i ⊆ domain k (R*blockLength J g.P g.H) := by
  intro x hx
  have hr := g.diagonalBox_region l b i hx
  have w := (within_iff ..).mp hr.1
  have r := (within_iff ..).mp hr.2
  have wo := hgeom.ordered_times g.writeLane.margin (g.start b i false) g.writeLane.lane_pos hx.1
  have ro := hgeom.ordered_times g.readLane.margin (g.start b i true) g.readLane.lane_pos hx.2
  let last := Fin.last (2*k)
  have hp : 0 ≤ g.start b i false := by simp [start,slotTime,blockLength]; positivity
  have hi : (i.val:ℝ)+1 ≤ J := by exact_mod_cast i.isLt
  have hi' := mul_le_mul_of_nonneg_right hi (show 0 ≤ (g.P:ℝ) from g.P.2)
  rw [add_mul,one_mul] at hi'
  have hH : 4 ≤ (g.H:ℝ) := by
    apply le_trans _ g.capacity
    have n := mul_nonneg (Nat.cast_nonneg i.val) (show 0 ≤ (g.P:ℝ) from g.P.2)
    linarith [g.period]
  have hbr : (b.val:ℝ)+1 ≤ R := by exact_mod_cast b.isLt
  have blk : 0 ≤ blockLength J g.P g.H := by unfold blockLength; positivity
  have ht := mul_le_mul_of_nonneg_right hbr blk
  rw [add_mul,one_mul] at ht
  have hS : g.start b i true=g.start b i false+g.H := by simp [start]
  have hfin : g.start b i true+4 ≤ (R:ℝ)*blockLength J g.P g.H := by
    apply le_trans _ ht
    simp only [start,if_true,slotTime,blockLength]
    have Hpos : 0 ≤ (g.H:ℝ) := g.H.2
    linarith only [hi',g.period,Hpos]
  have h₀ (y : ArmTimes k) : atLabel y 0=y 0 := by simp [atLabel]
  constructor
  · rw [h₀]; linarith [(w 0).1]
  refine ⟨?_,?_,?_⟩
  · rw [atLabel_last,h₀]
    linarith [(w last).2,(r 0).1]
  · rw [atLabel_last]
    exact (by linarith [(r last).2])
  · intro q
    simpa only [atLabel_last,h₀] using (show (x.1 0 ≤ x.1 q ∧ x.1 q ≤ x.1 last) ∧ (x.2 0 ≤ x.2 q ∧ x.2 q ≤ x.2 last) from
      ⟨⟨wo (Fin.zero_le q),wo (Fin.le_last q)⟩,⟨ro (Fin.zero_le q),ro (Fin.le_last q)⟩⟩)

end PredictiveMemory.CubicExperiment.Calendar.Schedule
