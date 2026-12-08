import PredictiveMemory.BExperimentBankSum
import PredictiveMemory.BExperimentBankLocate

/-! Unique chronological bank and moving pass at each time. Block boundaries
and finite-horizon endpoints are included; physical rest fixes both readings
at the boundary shared by two segments. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped NNReal
namespace PredictiveMemory.CubicExperiment.Calendar
open Replay ScoreDesign
variable {k S : ℕ}

theorem cover_clock {R : ℕ} (hR : 0 < R) {d t : ℝ} (ht : t ∈ Icc (0:ℝ) (R*d)) :
    ∃ b : Fin R, t ∈ Icc (b.val*d) (b.val*d+d) := by
  induction R with
  | zero => omega
  | succ n ih =>
    by_cases h : t ≤ n*d
    · cases n with
      | zero => exact ⟨0,by simpa using ht⟩
      | succ n =>
        obtain ⟨b,hb⟩ := ih (by omega) ⟨ht.1,h⟩
        exact ⟨b.castSucc,hb⟩
    · exact ⟨Fin.last n,⟨(lt_of_not_ge h).le,by simpa [add_mul] using ht.2⟩⟩

/-- Calendar stage and phase. The bank input on either side is exactly the
write segment (or common read segment) placed at the stated absolute time. -/
structure Schedule (D : ScoreDesign k S) (J : ℕ) where
  P : ℝ≥0
  H : ℝ≥0
  margin : ℝ
  rootLo : ℝ
  rootLength : ℝ
  period : 4 < (P:ℝ)
  capacity : J*(P:ℝ) ≤ H
  writeLane : OuterSettings D margin rootLo rootLength (4/100)
  readLane : OuterSettings D margin rootLo rootLength (5/100)

namespace Schedule
variable {D : ScoreDesign k S} {J : ℕ}

def B (g : Schedule D J) := designBank D J g.P g.H g.margin
def input (g : Schedule D J) (ps : List (WriteSphere (J*S/4))) (side : Bool) := programInput (g.B.history side ps)
def lane (read : Bool) : ℝ := if read then 5/100 else 4/100
def start (g : Schedule D J) (b i : ℕ) (read : Bool) := slotTime J g.P g.H b i + (if read then (g.H:ℝ) else 0)
def bins (ps : List (WriteSphere (J*S/4))) (side read : Bool) (b : Fin ps.length) (z : Fin (J*S)) :=
  if read then sign (entries (chosen ps b) z) else entries (if side then chosen ps b else -chosen ps b) z

theorem bins_bound (ps : List (WriteSphere (J*S/4))) (side read : Bool) (b : Fin ps.length) (z : Fin (J*S)) :
    |bins ps side read b z| ≤ 1 := by cases read <;> first | exact sign_bound _ | exact abs_entry_le _ _

def phasePrefix (g : Schedule D J) (ps : List (WriteSphere (J*S/4))) (side read : Bool) (b : Fin ps.length) :=
  let ss := earlier g.B side ps b
  if read then ss++g.B.writes (if side then chosen ps b else -chosen ps b) else ss

def suffix (g : Schedule D J) (ps : List (WriteSphere (J*S/4))) (side read : Bool) (b : Fin ps.length) :=
  let vv := later g.B side ps b
  if read then vv else g.B.reads (chosen ps b)++vv

def segLength (g : Schedule D J) (read : Bool) := if read then J*g.P+2*g.H else g.H

theorem settings (g : Schedule D J) (read : Bool) : OuterSettings D g.margin g.rootLo g.rootLength (lane read) := by
  cases read <;> first | exact g.writeLane | exact g.readLane

theorem prefix_rest (g : Schedule D J) (ps : List (WriteSphere (J*S/4))) (side read : Bool) (b : Fin ps.length) :
    resting (g.phasePrefix ps side read b) := by
  have h := earlier_rest g.writeLane.toLaneSettings g.readLane.toLaneSettings g.period g.capacity side ps b.val
  cases read
  · exact h
  · exact after_write g.writeLane.toLaneSettings g.period g.capacity _ h _

theorem prefix_start (g : Schedule D J) (ps : List (WriteSphere (J*S/4))) (side read : Bool) (b : Fin ps.length) (i : Fin J) :
    (duration (g.phasePrefix ps side read b):ℝ)+i.val*g.P=g.start b i read := by
  cases read with
  | false => rw [start,show g.phasePrefix ps side false b=earlier g.B side ps b by rfl,B,prefix_time]; simp [slotTime]
  | true =>
    rw [start,show g.phasePrefix ps side true b=earlier g.B side ps b++g.B.writes _ by rfl,B,start_write,prefix_time]
    simp [slotTime]; ring

theorem input_eq (g : Schedule D J) (ps : List (WriteSphere (J*S/4))) (side read : Bool) (b : Fin ps.length) :
    g.input ps side=programInput (((g.phasePrefix ps side read b)++
        [(arrayPath D J g.P g.margin (lane read) (bins ps side read b)).segment (g.segLength read)])++
        g.suffix ps side read b) := by
  have he : g.input ps side=bankInput g.B (earlier g.B side ps b) (later g.B side ps b) (if side then chosen ps b else -chosen ps b) (chosen ps b) := by
    unfold input; rw [history_at_stage g.B side ps b]; rfl
  cases read with
  | false => exact he.trans (input_write D g.margin ..)
  | true => exact he.trans (input_read D g.margin ..)

theorem length_capacity (g : Schedule D J) (phase : Bool) : J*(g.P:ℝ) ≤ g.segLength phase := by
  cases phase with
  | false => exact g.capacity
  | true =>
    change _ ≤ ((J*g.P+2*g.H:ℝ≥0):ℝ)
    push_cast; exact le_add_of_nonneg_right (by positivity)

theorem segment_of_slot (g : Schedule D J) (ps : List (WriteSphere (J*S/4))) (side read : Bool) (b : Fin ps.length)
    (i : Fin J) {q : ℝ} (hq : q-g.start b i read ∈ Icc (0:ℝ) 4) :
    q-(duration (g.phasePrefix ps side read b):ℝ) ∈ Icc (0:ℝ) (g.segLength read) := by
  rw [← g.prefix_start ps side read b i] at hq
  have hi : (i.val:ℝ)+1 ≤ J := by exact_mod_cast i.isLt
  have h := mul_le_mul_of_nonneg_right hi (show 0 ≤ (g.P:ℝ) from g.P.2)
  constructor
  · nlinarith [hq.1,mul_nonneg (Nat.cast_nonneg i.val) (show 0 ≤ (g.P:ℝ) from g.P.2)]
  · rw [add_mul,one_mul] at h
    exact (show q-(duration (g.phasePrefix ps side read b):ℝ) ≤ J*g.P by linarith [hq.2,g.period]).trans (g.length_capacity read)

theorem slot_states (g : Schedule D J) (ps : List (WriteSphere (J*S/4))) (side read : Bool) (b : Fin ps.length)
    (i : Fin J) {q : ℝ} (hq : q-g.start b i read ∈ Icc (0:ℝ) 4) :
    let p := localPass D g.margin (lane read) (fun l => bins ps side read b (finProdFinEquiv (i,l)))
    position (g.input ps side) q=p.displacement (q-g.start b i read) ∧
      velocity (g.input ps side) q=p.speed (q-g.start b i read)/2 := by
  have hpre := g.prefix_rest ps side read b
  have hs := (g.settings read).toLaneSettings.executed_pass g.period _ (bins_bound ps side read b) _ (g.phasePrefix ps side read b) (g.suffix ps side read b)
    hpre.1 hpre.2 i (g.segment_of_slot ps side read b i hq)
  have hx : q-(duration (g.phasePrefix ps side read b):ℝ)-i.val*g.P=q-g.start b i read := by rw [← g.prefix_start ps side read b i]; ring
  rw [hx] at hs
  simpa only [add_sub_cancel,← g.input_eq ps side read b] using hs hq

theorem slot_mark (g : Schedule D J) (ps : List (WriteSphere (J*S/4))) (side read : Bool) (b : Fin ps.length) (i : Fin J) :
    ∀ᵐ q, q-g.start b i read ∈ Icc (0:ℝ) 4 →
      terminalMark (g.input ps side) q=(localPass D g.margin (lane read) (fun l => bins ps side read b (finProdFinEquiv (i,l)))).acceleration (q-g.start b i read) := by
  have h := (g.settings read).toLaneSettings.executed_acc g.period _ (bins_bound ps side read b) (g.segLength read) (g.phasePrefix ps side read b) (g.suffix ps side read b)
    (g.prefix_rest ps side read b).1 (g.prefix_rest ps side read b).2 i
  filter_upwards [h] with q hq hslot
  have hseg := g.segment_of_slot ps side read b i hslot
  have eq : q-(duration (g.phasePrefix ps side read b):ℝ)-i.val*g.P=q-g.start b i read := by rw [← g.prefix_start ps side read b i]; ring
  rw [eq,← g.input_eq ps side read b] at hq
  exact hq ⟨by linarith [hseg.1],by linarith [hseg.2]⟩ hslot

end Schedule
end PredictiveMemory.CubicExperiment.Calendar
