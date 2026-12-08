import PredictiveMemory.BUpperScheduleTiming
import PredictiveMemory.BUpperScheduleRegular

/-! The time intervals seen by each solved register. The two normalized
detail pulses supply a full erase and a full sample, also at every reuse. -/
noncomputable section
open Set MeasureTheory Real
namespace PredictiveMemory.Cubic.Schedule.Grid
variable {B : ℕ} (G : Grid B)

structure DetailStrips (record prestart erase : ℝ → ℝ) (z a d h r w : ℝ) : Prop where
  record_off : ∀ t ∈ Icc (z-6*r) (z+d), (t ≤ a ∨ a+h ≤ t) → record t=0
  record_core : ∀ t ∈ Icc (a+w) (a+h-w), record t=1
  record_bounds : ∀ t ∈ Icc (z-6*r) (z+d), 0 ≤ record t ∧ record t ≤ 1
  prestart_off : ∀ t ∈ Icc (z-6*r) (z+d), (t ≤ a-2*r ∨ a ≤ t) → prestart t=0
  erase_off : ∀ t ∈ Icc (z-6*r) (z+d), (t ≤ z-6*r ∨ z-4*r ≤ t) → erase t=0
  prestart_mass : (∫ t in (a-2*r)..a, prestart t)=1
  erase_mass : (∫ t in (z-6*r)..(z-4*r), erase t)=1

theorem detail_strips (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (l : Fin B) :
    DetailStrips (G.record j (detail g l)) (G.prestart j (detail g l))
      (G.detailErase j (detail g l)) (G.groupStart j k g) (G.cellStart j k g l)
      G.groupLength G.h G.r G.w := by
  let o := (g:ℝ)*G.groupLength+(l:ℝ)*G.h
  let q := (g:ℝ)*G.groupLength
  have go := G.groupOffset g
  have lo := G.cellInGroup l
  have hl : (G.groupStart j k g) ≤ G.cellStart j k g l := by dsimp [cellStart]; linarith only [lo.1]
  have hu : G.cellStart j k g l+G.h ≤ G.groupStart j k g+G.groupLength := by dsimp [cellStart]; linarith only [lo.2]
  have eq : G.cellStart j k g l=G.start j k+o := by dsimp [cellStart,groupStart,o];ring
  have eqg : G.groupStart j k g=G.start j k+q := rfl
  have fit : G.r ≤ 3*G.H/2 := by linarith only [G.narrow,G.h_group,G.group_H,G.H_pos]
  have inc {t : ℝ} (ht : (G.cellStart j k g l-2*G.r) ≤ t ∧ t ≤ G.cellStart j k g l+G.h) :
      t ∈ Icc (G.groupStart j k g-6*G.r) (G.groupStart j k g+G.groupLength) :=
    ⟨by linarith only [ht.1,hl,G.r_pos],ht.2.trans hu⟩
  constructor
  · intro t ht off
    rw [G.record_on_group j k g l ht]
    apply G.record_off j k _ _ (G.group_frame j k g ht)
    · change t ≤ G.start j k+o ∨ G.start j k+o+G.h ≤ t
      rwa [←eq]
    · linarith only [go.1,lo.1,G.r_pos]
    · linarith only [go.2,lo.2,G.narrow,G.h_group,G.group_H,G.r_pos]
  · intro t ht
    rw [G.record_on_group j k g l (inc ⟨by linarith only [ht.1,G.w_pos,G.r_pos],by linarith only [ht.2,G.w_pos]⟩)]
    apply Upper.gateTrain_one G.w_pos k
    rw [abs_le]; rw [eq] at ht
    dsimp [o,start,Upper.cycleStart] at ht; constructor <;> linarith only [ht.1,ht.2]
  · intro t ht; rw [G.record_on_group j k g l ht]; exact Upper.gateTrain_bounds ..
  · intro t ht off
    rw [G.prestart_on_group j k g l ht]
    apply G.strip_off j k G.r_pos _ _ (G.group_frame j k g ht)
    · rw [eq] at off; rcases off with h|h <;> [left;right] <;> dsimp [o] at h <;> linarith only [h]
    · linarith only [go.1,lo.1,G.r_pos]
    · linarith only [go.2,lo.2,G.narrow,G.h_group,G.group_H,G.r_pos,G.h_pos]
  · intro t ht off
    rw [G.erase_on_group j k g l ht]
    apply G.strip_off j k G.r_pos _ _ (G.group_frame j k g ht)
    · dsimp [groupStart] at off; rcases off with h|h <;> [left;right] <;> linarith only [h]
    · linarith only [go.1]
    · linarith only [go.2,G.narrow,G.h_group,G.group_H,G.r_pos,G.groupLength_pos]
  · rw [intervalIntegral.integral_congr (g:=unitStrip (3*G.H) (G.origin j+(o-G.r)) G.r) (by
      rw [uIcc_of_le (by linarith [G.r_pos])]
      intro t ht; exact G.prestart_on_group j k g l (inc ⟨ht.1,by linarith only [ht.2,G.h_pos]⟩))]
    convert unitStrip_mass (p:=3*G.H) (c:=G.origin j+(o-G.r)) (by linarith [G.H_pos]) G.r_pos fit k using 2 <;>
      rw [eq] <;> dsimp [start,Upper.cycleStart] <;> ring
  · rw [intervalIntegral.integral_congr (g:=unitStrip (3*G.H) (G.origin j+(q-5*G.r)) G.r) (by
      rw [uIcc_of_le (by linarith [G.r_pos])]
      intro t ht; exact G.erase_on_group j k g l ⟨ht.1,by linarith only [ht.2,G.r_pos,G.groupLength_pos]⟩)]
    convert unitStrip_mass (p:=3*G.H) (c:=G.origin j+(q-5*G.r)) (by linarith [G.H_pos]) G.r_pos fit k using 2 <;>
      rw [eqg] <;> dsimp [start,Upper.cycleStart] <;> ring

include G in
theorem detail_parts (d : Fin (2*B)) : ∃ (g : Fin (2*B)) (l : Fin B), g.val≤1 ∧ detail g l=d := by
  have hi : d.val/B < 2 := (Nat.div_lt_iff_lt_mul G.B_pos).mpr d.isLt
  let g : Fin (2*B) := ⟨d.val/B,by have := G.B_pos; omega⟩
  let l : Fin B := ⟨d.val%B,Nat.mod_lt _ G.B_pos⟩
  refine ⟨g,l,by dsimp [g];omega,Fin.ext ?_⟩
  change d.val/B%2*B+d.val%B=d.val
  rw [Nat.mod_eq_of_lt hi,Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]

theorem coarse_timing (j : Fin 3) (i : Fin (2*B^2)) :
    Upper.CellTiming (G.coarse j i) (Upper.resetGate G.H 0 (G.origin j)) G.H
      (G.origin j) ((i:ℝ)*G.h) G.h G.w 0 :=
  Upper.concrete_timing G.H_pos (G.cellOffset i).1 G.h_pos (G.cellOffset i).2 G.w_pos le_rfl _

theorem permanent_timing (j : Fin 3) (g : Fin (2*B)) :
    Upper.CellTiming (G.permanent j g) (Upper.resetGate G.H 0 (G.origin j)) G.H
      (G.origin j) ((g:ℝ)*G.groupLength) G.groupLength G.w 0 :=
  Upper.concrete_timing G.H_pos (G.groupOffset g).1 G.groupLength_pos (G.groupOffset g).2 G.w_pos le_rfl _

theorem idle_off (j : Fin 3) (k : ℕ) {t : ℝ} (ht : t ∈ Icc (G.start j k) (G.start j (k+1)))
    (off : t ≤ G.start j k+9*G.H/4 ∨ G.start j k+11*G.H/4 ≤ t) : G.idle j t=0 := by
  apply unitStrip_zero (by linarith [G.H_pos])
  apply centers_outside (b:=G.origin j) (k:=k) (by linarith [G.H_pos])
    (by linarith [G.H_pos]) (by linarith [G.H_pos])
  · exact ht.1
  · rw [G.next] at ht; exact ht.2
  · dsimp [start,Upper.cycleStart] at off; rcases off with h|h <;> [left;right] <;> linarith only [h]

theorem idle_before (j : Fin 3) {t : ℝ} (ht : t ≤ G.origin j) : G.idle j t=0 := by
  apply unitStrip_zero (by linarith [G.H_pos]); intro k
  apply le_trans _ (neg_le_abs _)
  linarith only [ht,G.H_pos,mul_nonneg (by linarith [G.H_pos] : 0 ≤ 3*G.H) (Nat.cast_nonneg (α:=ℝ) k)]

theorem idle_mass (j : Fin 3) (k : ℕ) :
    (∫ t in (G.start j k+9*G.H/4)..(G.start j k+11*G.H/4), G.idle j t)=1 := by
  convert unitStrip_mass (p:=3*G.H) (c:=G.origin j+5*G.H/2) (r:=G.H/4)
    (by linarith [G.H_pos]) (by linarith [G.H_pos]) (by linarith [G.H_pos]) k using 2 <;>
    dsimp [start,Upper.cycleStart] <;> ring

end PredictiveMemory.Cubic.Schedule.Grid
