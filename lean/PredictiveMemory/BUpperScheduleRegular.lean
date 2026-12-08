import PredictiveMemory.BUpperScheduleGrid

/-! Regularity and uniform bounds on every gate read from the one evolving
clock, including the initial startup blend. -/
noncomputable section
open Set Metric Real
namespace PredictiveMemory.Cubic.Schedule.Grid
variable {B : ℕ} (G : Grid B)

private theorem reg_record (H o d w a : ℝ) :
    LocallyLipschitz (Upper.recordGate H o d w a) :=
  (Upper.gateTrain_regular _ _ _ _).comp (LipschitzWith.id.locallyLipschitz.sub (LocallyLipschitz.const a))

private theorem reg_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ)
    (h : ∀ i, LocallyLipschitz (F i)) :
    LocallyLipschitz fun t => ∑ i ∈ s, F i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (LocallyLipschitz.const (α:=ℝ) (0:ℝ))
  | @insert i s hi ih => simpa [Finset.sum_insert hi] using (h i).add ih

theorem coarse_regular (j : Fin 3) (i : Fin (2*B^2)) : LocallyLipschitz (G.coarse j i) := reg_record _ _ _ _ _
theorem permanent_regular (j : Fin 3) (g : Fin (2*B)) : LocallyLipschitz (G.permanent j g) := reg_record _ _ _ _ _
theorem idle_regular (j : Fin 3) : LocallyLipschitz (G.idle j) := unitStrip_regular _ _ _
theorem record_regular (j : Fin 3) (d : Fin (2*B)) : LocallyLipschitz (G.record j d) := by
  unfold record; apply reg_sum; intro i
  by_cases h : i.val%2=d.val/B
  · simp only [if_pos h]; exact reg_record _ _ _ _ _
  · simp only [if_neg h]; exact LocallyLipschitz.const _
theorem prestart_regular (j : Fin 3) (d : Fin (2*B)) : LocallyLipschitz (G.prestart j d) := by
  unfold prestart; apply reg_sum; intro i
  by_cases h : i.val%2=d.val/B
  · simp only [if_pos h]; exact unitStrip_regular _ _ _
  · simp only [if_neg h]; exact LocallyLipschitz.const _
theorem detailErase_regular (j : Fin 3) (d : Fin (2*B)) : LocallyLipschitz (G.detailErase j d) := by
  unfold detailErase; apply reg_sum; intro i
  by_cases h : i.val%2=d.val/B
  · simp only [if_pos h]; exact unitStrip_regular _ _ _
  · simp only [if_neg h]; exact LocallyLipschitz.const _
theorem duration_regular (j : Fin 3) (i : Fin (2*B^2)) : LocallyLipschitz (fun t => (G.duration j i t:ℝ))  := by
  change LocallyLipschitz (fun t => G.h*Upper.recordGate G.H ((i:ℝ)*G.h) (2*G.H+G.h-(i:ℝ)*G.h) G.h (G.origin j) t)
  exact (show ContDiff ℝ 1 (fun x : ℝ => G.h*x) by fun_prop).locallyLipschitz.comp
    (reg_record G.H ((i:ℝ)*G.h) (2*G.H+G.h-(i:ℝ)*G.h) G.h (G.origin j))

theorem coarse_bounds (j : Fin 3) (i : Fin (2*B^2)) (t : ℝ) : 0 ≤ G.coarse j i t ∧ G.coarse j i t ≤ 1 :=
  Upper.gateTrain_bounds ..
theorem permanent_bounds (j : Fin 3) (g : Fin (2*B)) (t : ℝ) : 0 ≤ G.permanent j g t ∧ G.permanent j g t ≤ 1 :=
  Upper.gateTrain_bounds ..
theorem idle_nonneg (j : Fin 3) (t : ℝ) : 0 ≤ G.idle j t := unitStrip_nonneg (by linarith [G.H_pos]) ..
theorem record_nonneg (j : Fin 3) (d : Fin (2*B)) (t : ℝ) : 0 ≤ G.record j d t := by
  apply Finset.sum_nonneg; intros; split_ifs
  · exact (Upper.gateTrain_bounds ..).1
  · exact le_rfl
theorem prestart_nonneg (j : Fin 3) (d : Fin (2*B)) (t : ℝ) : 0 ≤ G.prestart j d t := by
  apply Finset.sum_nonneg; intros; split_ifs
  · exact unitStrip_nonneg G.r_pos ..
  · exact le_rfl
theorem detailErase_nonneg (j : Fin 3) (d : Fin (2*B)) (t : ℝ) : 0 ≤ G.detailErase j d t := by
  apply Finset.sum_nonneg; intros; split_ifs
  · exact unitStrip_nonneg G.r_pos ..
  · exact le_rfl

theorem coarse_bounded (j : Fin 3) (i : Fin (2*B^2)) : ∃ C, ∀ t, |G.coarse j i t| ≤ C :=
  ⟨1,fun t => by rw [abs_of_nonneg (G.coarse_bounds j i t).1]; exact (G.coarse_bounds j i t).2⟩
theorem permanent_bounded (j : Fin 3) (g : Fin (2*B)) : ∃ C, ∀ t, |G.permanent j g t| ≤ C :=
  ⟨1,fun t => by rw [abs_of_nonneg (G.permanent_bounds j g t).1]; exact (G.permanent_bounds j g t).2⟩

private theorem strip_le {r : ℝ} (hr : 0 < r) (p c t : ℝ) : unitStrip p c r t ≤ 1/stripMass r :=
  div_le_div_of_nonneg_right (Upper.gateTrain_bounds ..).2 (stripMass_pos hr).le

theorem idle_bounded (j : Fin 3) : ∃ C, ∀ t, |G.idle j t| ≤ C :=
  ⟨_,fun t => by rw [abs_of_nonneg (G.idle_nonneg j t)]; exact strip_le (by linarith [G.H_pos]) ..⟩

theorem record_bounded (j : Fin 3) (d : Fin (2*B)) : ∃ C, ∀ t, |G.record j d t| ≤ C := by
  refine ⟨∑ _ : Fin (2*B), (1:ℝ),fun t => ?_⟩
  rw [abs_of_nonneg (G.record_nonneg j d t)]; apply Finset.sum_le_sum; intros; split_ifs
  · exact (Upper.gateTrain_bounds ..).2
  · exact zero_le_one

theorem prestart_bounded (j : Fin 3) (d : Fin (2*B)) : ∃ C, ∀ t, |G.prestart j d t| ≤ C := by
  refine ⟨∑ _ : Fin (2*B), (1/stripMass G.r),fun t => ?_⟩
  rw [abs_of_nonneg (G.prestart_nonneg j d t)]; apply Finset.sum_le_sum; intros; split_ifs
  · exact strip_le G.r_pos ..
  · exact div_nonneg zero_le_one (stripMass_pos G.r_pos).le

theorem detailErase_bounded (j : Fin 3) (d : Fin (2*B)) : ∃ C, ∀ t, |G.detailErase j d t| ≤ C := by
  refine ⟨∑ _ : Fin (2*B), (1/stripMass G.r),fun t => ?_⟩
  rw [abs_of_nonneg (G.detailErase_nonneg j d t)]; apply Finset.sum_le_sum; intros; split_ifs
  · exact strip_le G.r_pos ..
  · exact div_nonneg zero_le_one (stripMass_pos G.r_pos).le

theorem duration_bounded (j : Fin 3) (i : Fin (2*B^2)) : ∃ C, ∀ t, |(G.duration j i t:ℝ)| ≤ C :=
  ⟨1,fun t => by rw [abs_of_nonneg (G.duration j i t).2.1]; exact (G.duration j i t).2.2⟩

def blend (j : Fin 3) (t : ℝ) := Upper.rawBlend G.H j (max 0 t)

theorem blend_eq (j : Fin 3) {t : ℝ} (ht : 0 ≤ t) : G.blend j t=Upper.rawBlend G.H j t := by simp [blend,ht]

theorem blend_regular (j : Fin 3) : LocallyLipschitz (G.blend j) := by
  have h : LocallyLipschitz (Upper.rawBlend G.H j) := by
    unfold Upper.rawBlend
    have a := ((LocallyLipschitz.const (3*G.H/4)).sub
      (lipschitz_infDist_pt (Upper.centers (3*G.H) ((j:ℝ)*G.H+5*G.H/4))).locallyLipschitz).const_max 0
    split_ifs
    · exact a.add (((LocallyLipschitz.const G.H).sub LipschitzWith.id.locallyLipschitz).const_max 0)
    · exact a.add (LocallyLipschitz.const (0:ℝ))
  exact h.comp (LipschitzWith.id.locallyLipschitz.const_max 0)

theorem blend_bounded (j : Fin 3) : ∃ C, ∀ t, |G.blend j t| ≤ C := by
  refine ⟨2*G.H,fun t => ?_⟩
  unfold blend
  rw [abs_of_nonneg (Upper.rawBlend_nonneg ..)]
  unfold Upper.rawBlend
  let s := max 0 t
  change max 0 (_-infDist s _) + (if j=0 then max 0 (G.H-s) else 0) ≤ _
  have x : 0 ≤ infDist s (Upper.centers (3*G.H) ((j:ℝ)*G.H+5*G.H/4)) := infDist_nonneg
  have a : 0 ≤ s := le_max_left .. 
  split_ifs <;> repeat' rw [max_def]
  all_goals split_ifs <;> linarith [G.H_pos]

end PredictiveMemory.Cubic.Schedule.Grid
