import PredictiveMemory.BUpperTransferGates
import PredictiveMemory.BUpperRegisterLayout

/-! The clock grid used by the three online banks. A group has B cells, a
window has 2B groups, and the next use of the same bank starts after 3H. -/
noncomputable section
open Real Set Metric MeasureTheory
namespace PredictiveMemory.Cubic.Schedule

structure Grid (B : ℕ) where
  h : ℝ
  w : ℝ
  r : ℝ
  B_pos : 0 < B
  h_pos : 0 < h
  h_le : h ≤ 1
  w_pos : 0 < w
  taper : 2*w ≤ h
  r_pos : 0 < r
  narrow : 8*r ≤ h

namespace Grid
variable {B : ℕ} (G : Grid B)

def groupLength := (B:ℝ)*G.h
def H := (B:ℝ)^2*G.h
def origin (j : Fin 3) := (j:ℝ)*G.H
def start (j : Fin 3) (k : ℕ) := Upper.cycleStart G.H (G.origin j) k
def groupStart (j : Fin 3) (k : ℕ) (g : Fin (2*B)) := G.start j k+(g:ℝ)*G.groupLength
def cellStart (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (l : Fin B) := G.groupStart j k g+(l:ℝ)*G.h

def cell (g : Fin (2*B)) (l : Fin B) : Fin (2*B^2) :=
  ⟨g.val*B+l.val,by
    have h : g.val*B+l.val < (g.val+1)*B := by rw [add_mul,one_mul]; omega
    exact h.trans_le (by rw [pow_two,←mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt g.isLt))⟩

def detail (g : Fin (2*B)) (l : Fin B) : Fin (2*B) :=
  ⟨g.val%2*B+l.val,by
    have h : g.val%2*B+l.val < (g.val%2+1)*B := by rw [add_mul,one_mul]; omega
    exact h.trans_le (Nat.mul_le_mul_right _ (by omega))⟩

theorem cellParts (g : Fin (2*B)) (l : Fin B) :
    (detail g l).val/B = g.val%2 ∧ (detail g l).val%B=l.val := by
  have hb := l.isLt
  constructor
  · change (g.val%2*B+l.val)/B=_
    rw [Nat.mul_comm (g.val%2),Nat.mul_add_div (Nat.zero_lt_of_lt hb),Nat.div_eq_of_lt hb,Nat.add_zero]
  · simp [detail,Nat.mod_eq_of_lt hb]

theorem groupLength_pos : 0 < G.groupLength := mul_pos (Nat.cast_pos.mpr G.B_pos) G.h_pos
theorem H_pos : 0 < G.H := mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr G.B_pos)) G.h_pos
theorem h_group : G.h ≤ G.groupLength := le_mul_of_one_le_left G.h_pos.le (by exact_mod_cast G.B_pos)
theorem group_H : G.groupLength ≤ G.H := by
  change (B:ℝ)*G.h ≤ (B:ℝ)^2*G.h
  apply mul_le_mul_of_nonneg_right _ G.h_pos.le
  rw [sq]; exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast G.B_pos)

theorem groupOffset (g : Fin (2*B)) : 0 ≤ (g:ℝ)*G.groupLength ∧
    (g:ℝ)*G.groupLength+G.groupLength ≤ 2*G.H := by
  have h : (g:ℝ)+1 ≤ 2*(B:ℝ) := by exact_mod_cast Nat.succ_le_of_lt g.isLt
  have h' := mul_le_mul_of_nonneg_right h G.groupLength_pos.le
  exact ⟨mul_nonneg (Nat.cast_nonneg _) G.groupLength_pos.le,(by dsimp [groupLength,H] at *; linarith only [h'])⟩

theorem cellOffset (i : Fin (2*B^2)) : 0 ≤ (i:ℝ)*G.h ∧ (i:ℝ)*G.h+G.h ≤ 2*G.H := by
  have h : (i:ℝ)+1 ≤ 2*(B:ℝ)^2 := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  exact ⟨mul_nonneg (Nat.cast_nonneg _) G.h_pos.le,(by dsimp [H]; linarith only [mul_le_mul_of_nonneg_right h G.h_pos.le])⟩

theorem relativeCell (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (l : Fin B) :
    G.cellStart j k g l=G.start j k+((cell g l : ℕ):ℝ)*G.h := by
  simp only [cellStart,groupStart,cell,groupLength,Nat.cast_add,Nat.cast_mul]; ring

theorem next (j : Fin 3) (k : ℕ) : G.start j (k+1)=G.start j k+3*G.H := by
  simp only [start,Upper.cycleStart,Nat.cast_add_one]; ring

theorem gOrder {g g' : Fin (2*B)} (h : g.val < g'.val) :
    (g:ℝ)*G.groupLength+G.groupLength ≤ (g':ℝ)*G.groupLength := by
  have a : (g:ℝ)+1 ≤ g' := by exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_right a G.groupLength_pos.le]

theorem cellInGroup (l : Fin B) : 0 ≤ (l:ℝ)*G.h ∧ (l:ℝ)*G.h+G.h ≤ G.groupLength := by
  have hl : (l:ℝ)+1 ≤ B := by exact_mod_cast l.isLt
  exact ⟨mul_nonneg (Nat.cast_nonneg _) G.h_pos.le,(by unfold groupLength; linarith only [mul_le_mul_of_nonneg_right hl G.h_pos.le])⟩

def coarse (j : Fin 3) (i : Fin (2*B^2)) := Upper.recordGate G.H ((i:ℝ)*G.h) G.h G.w (G.origin j)
def permanent (j : Fin 3) (g : Fin (2*B)) := Upper.recordGate G.H ((g:ℝ)*G.groupLength) G.groupLength G.w (G.origin j)

def idle (j : Fin 3) := unitStrip (3*G.H) (G.origin j+5*G.H/2) (G.H/4)

def record (j : Fin 3) (d : Fin (2*B)) (t : ℝ) : ℝ :=
  ∑ g : Fin (2*B), if g.val%2=d.val/B then
    Upper.recordGate G.H ((g:ℝ)*G.groupLength+((d.val%B:ℕ):ℝ)*G.h) G.h G.w (G.origin j) t else 0

def prestart (j : Fin 3) (d : Fin (2*B)) (t : ℝ) : ℝ :=
  ∑ g : Fin (2*B), if g.val%2=d.val/B then
    unitStrip (3*G.H) (G.origin j+(g:ℝ)*G.groupLength+((d.val%B:ℕ):ℝ)*G.h-G.r) G.r t else 0

def detailErase (j : Fin 3) (d : Fin (2*B)) (t : ℝ) : ℝ :=
  ∑ g : Fin (2*B), if g.val%2=d.val/B then
    unitStrip (3*G.H) (G.origin j+(g:ℝ)*G.groupLength-5*G.r) G.r t else 0

def durationGate (j : Fin 3) (i : Fin (2*B^2)) (t : ℝ) :=
  let o := (i:ℝ)*G.h
  Upper.recordGate G.H o (2*G.H+G.h-o) G.h (G.origin j) t

def duration (j : Fin 3) (i : Fin (2*B^2)) (t : ℝ) : unitInterval :=
  ⟨G.h*G.durationGate j i t,⟨mul_nonneg G.h_pos.le (Upper.gateTrain_bounds ..).1,
    (mul_le_of_le_one_right G.h_pos.le (Upper.gateTrain_bounds ..).2).trans G.h_le⟩⟩

theorem duration_eq (j : Fin 3) (i : Fin (2*B^2)) (k : ℕ) {t : ℝ}
    (ht : t ∈ Icc (G.start j k) (G.start j k+2*G.H)) :
    (G.duration j i t:ℝ) = max 0 (min (t-(G.start j k+(i:ℝ)*G.h)) G.h) := by
  let o := (i:ℝ)*G.h
  let L := 2*G.H+G.h-o
  let c := o+L/2
  let y := t-G.start j k
  have hr := G.h_pos
  have hb := G.H_pos
  have ob := G.cellOffset i
  have hLen : G.h ≤ L/2 := by dsimp [L,o]; linarith only [ob.2]
  have hY : 0 ≤ y ∧ y ≤ 2*G.H := by dsimp [y]; exact ⟨sub_nonneg.mpr ht.1,by linarith only [ht.2]⟩
  have ha : ‖G.h‖=G.h := by simp [Real.norm_eq_abs,abs_of_pos hr]
  change G.h*Upper.gateTrain (3*G.H) c (L/2) G.h (t-G.origin j)=_
  have e₀ : t-(G.start j k+(i:ℝ)*G.h)=y-o := by dsimp [y,o]; ring
  rw [e₀]
  have time : t-G.origin j-(c+3*G.H*k)=y-c := by dsimp [y,start,Upper.cycleStart]; ring
  by_cases he : y ≤ o
  · rw [Upper.gateTrain_outside_cell (k:=k) (by positivity) hr ?_ ?_ ?_ ?_ (Or.inl ?_),mul_zero]
    · rw [max_eq_left]; exact (min_le_left ..).trans (sub_nonpos.mpr he)
    · dsimp [c,o]; linarith only [ob.1]
    · dsimp [c,L,o]; linarith only [G.h_group,G.group_H]
    · have hlow := ht.1
      change G.origin j+3*G.H*k ≤ t at hlow
      linarith only [hlow]
    · dsimp [y,start,Upper.cycleStart] at hY; push_cast; linarith only [hY.2,hb]
    · dsimp [c,L,y,start,Upper.cycleStart] at he ⊢; linarith only [he]
  · by_cases hd : o+G.h ≤ y
    · rw [Upper.gateTrain_one hr k ?_,mul_one,min_eq_right (by linarith),max_eq_right hr.le]
      rw [time,abs_le]; dsimp [c,L]; constructor <;> linarith only [hd,hY.2]
    · have near : |t-G.origin j-(c+3*G.H*k)| ≤ 3*G.H/2 := by
        rw [time,abs_le]; dsimp [c,L,o] at *
        constructor <;> linarith only [he,hd,ob.1,ob.2,G.h_group,G.group_H,hr]
      unfold Upper.gateTrain
      rw [nearest_cycle_center (by positivity) k near,time,abs_of_nonpos (by dsimp [c]; linarith only [hd,hLen])]
      have e : L/2 - -(y-c)=y-o := by dsimp [c]; ring
      have hp : 0 ≤ (y-o)/G.h := div_nonneg (by linarith) hr.le
      have hu : (y-o)/G.h ≤ 1 := (div_le_one hr).mpr (by linarith)
      rw [e,min_eq_right hu,max_eq_right hp,min_eq_left (by linarith),max_eq_right (by linarith)]
      field_simp

end Grid
end PredictiveMemory.Cubic.Schedule
