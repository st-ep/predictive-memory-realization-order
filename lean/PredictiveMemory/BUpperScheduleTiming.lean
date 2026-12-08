import PredictiveMemory.BUpperScheduleGrid

/-! Support of the reusable detail registers and their exact reset and
initial-value sampling masses, for each bank and every reuse cycle. -/
noncomputable section
open Set MeasureTheory Real
namespace PredictiveMemory.Cubic.Schedule.Grid
variable {B : ℕ} (G : Grid B)

theorem centers_outside {p b c r t : ℝ} (hp : 0 < p) (h₁ : b ≤ c-r) (h₂ : c+r ≤ b+p)
    (k : ℕ) (ht₁ : b+p*k ≤ t) (ht₂ : t ≤ b+p*k+p)
    (h : t ≤ c+p*k-r ∨ c+p*k+r ≤ t) (i : ℕ) : r ≤ |t-(c+p*i)| := by
  rcases lt_trichotomy i k with hi|rfl|hi
  · have a : (i:ℝ)+1 ≤ k := by exact_mod_cast hi
    apply le_trans _ (le_abs_self _)
    linarith only [mul_le_mul_of_nonneg_left a hp.le,ht₁,h₂]
  · rcases h with h|h
    · exact (by linarith only [h] : r ≤ -(t-(c+p*i))).trans (neg_le_abs _)
    · exact (by linarith only [h] : r ≤ t-(c+p*i)).trans (le_abs_self _)
  · have a : (k:ℝ)+1 ≤ i := by exact_mod_cast hi
    apply le_trans _ (neg_le_abs _)
    linarith only [mul_le_mul_of_nonneg_left a hp.le,ht₂,h₁]

theorem strip_off (j : Fin 3) (k : ℕ) {o r t : ℝ} (hr : 0 < r)
    (h₁ : -6*G.r ≤ o-r) (h₂ : o+r ≤ 3*G.H-6*G.r)
    (ht : t ∈ Icc (G.start j k-6*G.r) (G.start j k+3*G.H-6*G.r))
    (off : t ≤ G.start j k+o-r ∨ G.start j k+o+r ≤ t) :
    unitStrip (3*G.H) (G.origin j+o) r t=0 := by
  apply unitStrip_zero hr
  apply centers_outside (b:=G.origin j-6*G.r) (k:=k) (by linarith [G.H_pos])
    (by linarith only [h₁]) (by linarith only [h₂])
  · change _ ≤ t; dsimp [start,Upper.cycleStart] at ht; linarith only [ht.1]
  · dsimp [start,Upper.cycleStart] at ht; linarith only [ht.2]
  · dsimp [start,Upper.cycleStart] at off; rcases off with h|h <;> [left;right] <;> linarith only [h]

theorem record_off (j : Fin 3) (k : ℕ) {o d t : ℝ}
    (h₁ : -6*G.r ≤ o) (h₂ : o+d ≤ 3*G.H-6*G.r)
    (ht : t ∈ Icc (G.start j k-6*G.r) (G.start j k+3*G.H-6*G.r))
    (off : t ≤ G.start j k+o ∨ G.start j k+o+d ≤ t) :
    Upper.recordGate G.H o d G.w (G.origin j) t=0 := by
  apply Upper.gateTrain_zero G.w_pos
  apply centers_outside (b:=-6*G.r) (k:=k) (by linarith [G.H_pos])
    (by linarith only [h₁]) (by linarith only [h₂])
  · dsimp [start,Upper.cycleStart] at ht; linarith only [ht.1]
  · dsimp [start,Upper.cycleStart] at ht; linarith only [ht.2]
  · dsimp [start,Upper.cycleStart] at off; rcases off with h|h <;> [left;right] <;> linarith only [h]

theorem group_frame (j : Fin 3) (k : ℕ) (g : Fin (2*B)) {t : ℝ}
    (ht : t ∈ Icc (G.groupStart j k g-6*G.r) (G.groupStart j k g+G.groupLength)) :
    t ∈ Icc (G.start j k-6*G.r) (G.start j k+3*G.H-6*G.r) := by
  dsimp [groupStart] at ht
  constructor
  · linarith only [ht.1,(G.groupOffset g).1]
  · linarith only [ht.2,(G.groupOffset g).2,G.narrow,G.r_pos,G.h_group,G.group_H]

private theorem other_group (j : Fin 3) (k : ℕ) {g m : Fin (2*B)} (hne : m≠g) (parity : m.val%2=g.val%2)
    {t : ℝ} (ht : t ∈ Icc (G.groupStart j k g-6*G.r) (G.groupStart j k g+G.groupLength)) :
    t ≤ G.groupStart j k m-6*G.r ∨ G.groupStart j k m+G.groupLength ≤ t := by
  have ne : m.val≠g.val := fun h => hne (Fin.ext h)
  have ord : g.val+2 ≤ m.val ∨ m.val+2 ≤ g.val := by omega
  dsimp [groupStart] at *
  rcases ord with h|h
  · have c : (g:ℝ)+2 ≤ m := by exact_mod_cast h
    left; linarith only [ht.2,mul_le_mul_of_nonneg_right c G.groupLength_pos.le,G.narrow,G.r_pos,G.h_group]
  · have c : (m:ℝ)+2 ≤ g := by exact_mod_cast h
    right; linarith only [ht.1,mul_le_mul_of_nonneg_right c G.groupLength_pos.le,G.narrow,G.r_pos,G.h_group]

private theorem single_group (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (l : Fin B) {t : ℝ}
    (ht : t ∈ Icc (G.groupStart j k g-6*G.r) (G.groupStart j k g+G.groupLength))
    (F : Fin (2*B) → ℝ)
    (off : ∀ m, (t ≤ G.groupStart j k m-6*G.r ∨ G.groupStart j k m+G.groupLength ≤ t) → F m=0) :
    (∑ m : Fin (2*B), if m.val%2=(detail g l).val/B then F m else 0)=F g := by
  rw [Finset.sum_eq_single g,if_pos (cellParts g l).1.symm]
  · intro m _ ne
    split_ifs with h
    · exact off m (G.other_group j k ne (h.trans (cellParts g l).1) ht)
    · rfl
  · simp

theorem record_on_group (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (l : Fin B) {t : ℝ}
    (ht : t ∈ Icc (G.groupStart j k g-6*G.r) (G.groupStart j k g+G.groupLength)) :
    G.record j (detail g l) t =
      Upper.recordGate G.H ((g:ℝ)*G.groupLength+(l:ℝ)*G.h) G.h G.w (G.origin j) t := by
  unfold record
  rw [(cellParts g l).2]
  apply G.single_group j k g l ht
  intro m off
  apply G.record_off j k _ _ (G.group_frame j k g ht)
  · dsimp [groupStart] at off; rcases off with h|h <;> [left;right]
    · linarith only [h,(G.cellInGroup l).1,G.r_pos]
    · linarith only [h,(G.cellInGroup l).2]
  · linarith only [(G.groupOffset m).1,(G.cellInGroup l).1,G.r_pos]
  · linarith only [(G.groupOffset m).2,(G.cellInGroup l).2,G.h_group,G.group_H,G.narrow,G.r_pos]

theorem prestart_on_group (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (l : Fin B) {t : ℝ}
    (ht : t ∈ Icc (G.groupStart j k g-6*G.r) (G.groupStart j k g+G.groupLength)) :
    G.prestart j (detail g l) t =
      unitStrip (3*G.H) (G.origin j+((g:ℝ)*G.groupLength+(l:ℝ)*G.h-G.r)) G.r t := by
  unfold prestart
  rw [(cellParts g l).2]
  simp_rw [show ∀ x y z : ℝ, G.origin j+x+y-z=G.origin j+(x+y-z) by intros;ring]
  apply G.single_group j k g l ht
  intro m off
  apply G.strip_off j k G.r_pos _ _ (G.group_frame j k g ht)
  · dsimp [groupStart] at off; rcases off with h|h <;> [left;right]
    · linarith only [h,(G.cellInGroup l).1,G.r_pos]
    · linarith only [h,(G.cellInGroup l).2,G.h_pos]
  · linarith only [(G.groupOffset m).1,(G.cellInGroup l).1,G.r_pos]
  · linarith only [(G.groupOffset m).2,(G.cellInGroup l).2,G.h_group,G.group_H,G.narrow,G.r_pos,G.h_pos]

theorem erase_on_group (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (l : Fin B) {t : ℝ}
    (ht : t ∈ Icc (G.groupStart j k g-6*G.r) (G.groupStart j k g+G.groupLength)) :
    G.detailErase j (detail g l) t =
      unitStrip (3*G.H) (G.origin j+((g:ℝ)*G.groupLength-5*G.r)) G.r t := by
  unfold detailErase
  simp_rw [show ∀ x : ℝ, G.origin j+x-5*G.r=G.origin j+(x-5*G.r) by intros;ring]
  apply G.single_group j k g l ht
  intro m off
  apply G.strip_off j k G.r_pos _ _ (G.group_frame j k g ht)
  · dsimp [groupStart] at off; rcases off with h|h <;> [left;right] <;>
      linarith only [h,G.groupLength_pos,G.r_pos]
  · linarith only [(G.groupOffset m).1]
  · linarith only [(G.groupOffset m).2,G.h_group,G.group_H,G.narrow,G.r_pos,G.groupLength_pos]

end PredictiveMemory.Cubic.Schedule.Grid
