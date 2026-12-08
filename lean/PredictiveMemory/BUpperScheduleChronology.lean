import PredictiveMemory.BUpperScheduleGrid
import PredictiveMemory.BUpperCellShift
import PredictiveMemory.BUpperWindowReset
import PredictiveMemory.BUpperGroupLaws

/-! The clipped cell boundaries in an observed bank enumerate a genuine
prefix of the arriving input. Every zero-duration future cell advances the
same history by zero; all elapsed cell lengths telescope to the actual age. -/
noncomputable section
open Set Real
open scoped NNReal Topology
namespace PredictiveMemory.Cubic.Schedule.Grid
variable {B : ℕ} (G : Grid B)

theorem start_nonneg (j : Fin 3) (k : ℕ) : 0 ≤ G.start j k := by
  dsimp [start,Upper.cycleStart,origin]; have h := G.H_pos; positivity

def cut (j : Fin 3) (k : ℕ) (t : ℝ≥0) (i : ℕ) : ℝ≥0 :=
  ⟨min (t:ℝ) (G.start j k+(i:ℝ)*G.h),le_min t.2 (add_nonneg (G.start_nonneg j k)
    (mul_nonneg (Nat.cast_nonneg _) G.h_pos.le))⟩

def actualBlock (j : Fin 3) (k : ℕ) (t : ℝ≥0) (u : Input 1) (i : Fin (2*B^2)) : Upper.Block 1 :=
  ⟨durationNN (G.duration j i t),Upper.shiftInput u (G.cut j k t i)⟩

theorem cut_zero (j : Fin 3) (k : ℕ) (t : ℝ≥0) (ht : G.start j k ≤ t) :
    (G.cut j k t 0:ℝ)=G.start j k := by simp [cut,min_eq_right ht]

theorem cut_last (j : Fin 3) (k : ℕ) (t : ℝ≥0) (ht : (t:ℝ) ≤ G.start j k+2*G.H) :
    G.cut j k t (2*B^2)=t := by
  apply NNReal.eq; change min _ _=_
  apply min_eq_left
  push_cast; dsimp [H] at ht; linarith only [ht]

theorem cut_duration (j : Fin 3) (k : ℕ) (t : ℝ≥0)
    (ht : (t:ℝ) ∈ Icc (G.start j k) (G.start j k+2*G.H)) (i : Fin (2*B^2)) :
    (G.duration j i t:ℝ)=(G.cut j k t (i.val+1):ℝ)-(G.cut j k t i:ℝ) := by
  rw [G.duration_eq j i k ht]
  change _=min (t:ℝ) _ - min (t:ℝ) _
  push_cast
  by_cases h : (t:ℝ) ≤ G.start j k+(i:ℝ)*G.h
  · rw [min_eq_left h,min_eq_left (a:=(t:ℝ)) (by linarith only [h,G.h_pos]),sub_self,max_eq_left]
    exact (min_le_left ..).trans (sub_nonpos.mpr h)
  · rw [min_eq_right (le_of_not_ge h)]
    by_cases h' : (t:ℝ) ≤ G.start j k+((i:ℝ)+1)*G.h
    · rw [min_eq_left h',min_eq_left (by linarith only [h'] : (t:ℝ)-_ ≤ G.h),max_eq_right (by linarith only [h])]
    · rw [min_eq_right (le_of_not_ge h'),min_eq_right (by linarith only [h'] : G.h ≤ (t:ℝ)-_),max_eq_right G.h_pos.le];ring

theorem cut_advance (j : Fin 3) (k : ℕ) (t : ℝ≥0)
    (ht : (t:ℝ) ∈ Icc (G.start j k) (G.start j k+2*G.H)) (u : Input 1) (i : Fin (2*B^2)) :
    appendBlock (currentHistory u (G.cut j k t i)) (G.actualBlock j k t u i) =
      currentHistory u (G.cut j k t (i.val+1)) := by
  rw [actualBlock,append_current]
  congr 1
  apply NNReal.eq
  change (G.cut j k t i:ℝ)+(G.duration j i t:ℝ)=_
  linarith only [G.cut_duration j k t ht i]

theorem group_duration_sum (j : Fin 3) (k : ℕ) (t : ℝ≥0)
    (ht : (t:ℝ) ∈ Icc (G.start j k) (G.start j k+2*G.H)) (g : Fin (2*B)) :
    ∑ l : Fin B, (G.duration j (cell g l) t:ℝ) =
      (G.cut j k t ((g.val+1)*B):ℝ)-(G.cut j k t (g.val*B):ℝ) := by
  simp_rw [G.cut_duration j k t ht]
  let f := fun l : ℕ => (G.cut j k t (g.val*B+l):ℝ)
  calc
    _ = ∑ l : Fin B, (f (l.val+1)-f l.val) := by apply Finset.sum_congr rfl; intro l _; simp [f,cell,Nat.add_assoc]
    _ = f B-f 0 := by rw [Fin.sum_univ_eq_sum_range (fun l => f (l+1)-f l),Finset.sum_range_sub]
    _ = _ := by simp [f,Nat.add_mul]

theorem duration_sum (j : Fin 3) (k : ℕ) (t : ℝ≥0)
    (ht : (t:ℝ) ∈ Icc (G.start j k) (G.start j k+2*G.H)) :
    ∑ i : Fin (2*B^2), (G.duration j i t:ℝ)=(t:ℝ)-G.start j k := by
  simp_rw [G.cut_duration j k t ht]
  rw [Fin.sum_univ_eq_sum_range (fun i => (G.cut j k t (i+1):ℝ)-(G.cut j k t i:ℝ)),
    Finset.sum_range_sub (fun i => (G.cut j k t i:ℝ)),G.cut_zero j k t ht.1,G.cut_last j k t ht.2]

theorem group_duration_total (j : Fin 3) (k : ℕ) (t : ℝ≥0)
    (ht : (t:ℝ) ∈ Icc (G.start j k) (G.start j k+2*G.H)) :
    ∑ g : Fin (2*B), ∑ i : Fin B, (G.duration j (cell g i) t:ℝ)=(t:ℝ)-G.start j k := by
  simp_rw [G.group_duration_sum j k t ht]
  rw [Fin.sum_univ_eq_sum_range (fun g => (G.cut j k t ((g+1)*B):ℝ)-(G.cut j k t (g*B):ℝ)),
    Finset.sum_range_sub (fun i => (G.cut j k t (i*B):ℝ)),zero_mul,show 2*B*B=2*B^2 by ring,G.cut_zero j k t ht.1,G.cut_last j k t ht.2]

theorem positive_window {j : Fin 3} {t : ℝ≥0} (h : 0 < Upper.rawBlend G.H j t) :
    ∃ k : ℕ, (t:ℝ) ∈ Icc (G.start j k) (G.start j k+2*G.H) ∧
      (G.start j k=0 ∨ G.H/2 ≤ (t:ℝ)-G.start j k) := by
  rcases Upper.rawBlend_window j h with ⟨rfl,lt⟩|⟨k,lo,hi⟩
  · have zero : G.start 0 0=0 := by simp [start,origin,Upper.cycleStart]
    refine ⟨0,⟨by simpa only [zero] using t.2,by linarith only [lt,zero,G.H_pos]⟩,Or.inl zero⟩
  · change G.H/2 < (t:ℝ)-G.start j k at lo
    change (t:ℝ)-G.start j k < 2*G.H at hi
    exact ⟨k,⟨by linarith only [lo,G.H_pos],by linarith only [hi]⟩,Or.inr lo.le⟩

end PredictiveMemory.Cubic.Schedule.Grid
