import PredictiveMemory.BUpperScheduleStrips

/-! The missed recording time on any subinterval of a single cell is at
most twice the taper width. A moving summary sees sufficient mass in
every recent tracking interval, including at the final endpoint. -/
noncomputable section
open Set MeasureTheory Real
namespace PredictiveMemory.Cubic.Schedule.Grid
variable {B : ℕ} (G : Grid B)

theorem taper_omission {a b w c d : ℝ} (hw : 0 ≤ w) (hfit : a+2*w ≤ b)
    (f : ℝ → ℝ) (hf : Continuous f) (hb : ∀ t ∈ Icc a b, 0 ≤ f t ∧ f t ≤ 1)
    (hcore : ∀ t ∈ Icc (a+w) (b-w), f t=1) (hc : a ≤ c) (hd : c ≤ d) (he : d ≤ b) :
    (∫ s in c..d, |1-f s|) ≤ 2*w := by
  let g := fun s => max 0 (min 1 (f s))
  have hg : Continuous g := by dsimp [g]; fun_prop
  have eq {t} (ht : t ∈ Icc a b) : g t=f t := by
    dsimp only [g]; rw [min_eq_right (hb t ht).2,max_eq_right (hb t ht).1]
  have full := Upper.cell_strip_budget hw hfit g hg (fun t => ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩)
    (fun t ht => (eq ⟨by linarith only [ht.1,hw],by linarith only [ht.2,hw]⟩).trans (hcore t ht))
  rw [intervalIntegral.integral_congr (g:=fun s => |1-g s|) (by
    rw [uIcc_of_le hd]; intro t ht; change |1-f t|=|1-g t|; rw [eq ⟨hc.trans ht.1,ht.2.trans he⟩])]
  exact (intervalIntegral.integral_mono_interval hc hd he (.of_forall fun s => abs_nonneg (1-g s))
    ((continuous_const.sub hg).abs.intervalIntegrable a b)).trans full

theorem coarse_omission (j : Fin 3) (k : ℕ) (i : Fin (2*B^2)) {c d : ℝ}
    (hc : G.start j k+(i:ℝ)*G.h ≤ c) (hd : c ≤ d) (he : d ≤ G.start j k+(i:ℝ)*G.h+G.h) :
    (∫ s in c..d, |1-G.coarse j i s|) ≤ 2*G.w :=
  taper_omission G.w_pos.le (by linarith only [G.taper]) _ (G.coarse_regular j i).continuous
    (fun t _ => G.coarse_bounds j i t) (fun t ht => (G.coarse_timing j i).recording k t ht.1 ht.2) hc hd he

theorem detail_omission (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (l : Fin B) {c d : ℝ}
    (hc : G.cellStart j k g l ≤ c) (hd : c ≤ d) (he : d ≤ G.cellStart j k g l+G.h) :
    (∫ s in c..d, |1-G.record j (detail g l) s|) ≤ 2*G.w := by
  have S := G.detail_strips j k g l
  apply taper_omission G.w_pos.le (by linarith only [G.taper]) _ (G.record_regular j (detail g l)).continuous
    _ S.record_core hc hd he
  intro t ht
  apply S.record_bounds t
  dsimp [cellStart] at ht
  exact ⟨by linarith only [ht.1,(G.cellInGroup l).1,G.r_pos],by linarith only [ht.2,(G.cellInGroup l).2]⟩

theorem permanent_omission (j : Fin 3) (k : ℕ) (g : Fin (2*B)) {c d : ℝ}
    (hc : G.groupStart j k g ≤ c) (hd : c ≤ d) (he : d ≤ G.groupStart j k g+G.groupLength) :
    (∫ s in c..d, |1-G.permanent j g s|) ≤ 2*G.w :=
  taper_omission G.w_pos.le (by linarith only [G.taper,G.h_group]) _ (G.permanent_regular j g).continuous
    (fun t _ => G.permanent_bounds j g t) (fun t ht => (G.permanent_timing j g).recording k t ht.1 ht.2) hc hd he

theorem permanent_recent_mass (j : Fin 3) (k : ℕ) (g : Fin (2*B)) {width t : ℝ}
    (hw : 2*G.w ≤ width) (hlo : G.groupStart j k g+2*width ≤ t) (hhi : t ≤ G.groupStart j k g+G.groupLength) :
    width ≤ ∫ s in (t-2*width)..t, G.permanent j g s := by
  have h := G.permanent_omission j k g (c:=t-2*width) (d:=t) (by linarith only [hlo])
    (by linarith only [hw,G.w_pos]) hhi
  rw [intervalIntegral.integral_congr (g:=fun s => 1-G.permanent j g s) (by
    intro s _; exact abs_of_nonneg (sub_nonneg.mpr (G.permanent_bounds j g s).2)),
    intervalIntegral.integral_sub intervalIntegrable_const ((G.permanent_regular j g).continuous.intervalIntegrable ..),
    intervalIntegral.integral_const] at h
  simp only [smul_eq_mul,mul_one] at h; linarith only [hw,h]

end PredictiveMemory.Cubic.Schedule.Grid
