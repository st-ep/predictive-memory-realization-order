import PredictiveMemory.BExperimentBankRuns

/-! The complement of the positive cores. A pulse that can act keeps both
its nominal and its physical position inside the same expanded site band. -/
noncomputable section
open Real Set Filter
namespace PredictiveMemory.CubicExperiment.Calendar
open PreparedPath
variable {k S : ℕ}

def patchWidth (D : ScoreDesign k S) : Patch D → ℝ
  | .inl m => D.width m.val.1
  | .inr _ => D.width k

def active (D : ScoreDesign k S) (T lane : ℝ) : Patch D → ℝ → Prop
  | .inl m, t => let τ := crossing lane m.val.2; let h := T*D.width m.val.1/lane; t ∈ Icc (τ-2*h) (τ+3*h)
  | .inr l, t => let h := D.width k/(2*lane); let a := crossing lane (D.daughter l k)-h/2
                 let d := (7/4:ℝ)*T*h; t ∈ Icc a (a+2*d+h)

theorem patch_inactive (D : ScoreDesign k S) {T lane : ℝ} (hT : 1 ≤ T) (hl : 0 < lane)
    {p : Patch D} {t : ℝ} (ht : ¬active D T lane p t) (c : Component) : val (patchPath D T lane p) c t=0 := by
  cases p with
  | inl m =>
    obtain ⟨l,j,hm⟩ := marker_witness D m
    have hw : 0 < D.width m.val.1 := hm ▸ D.width_pos _ j.isLt.le
    exact val_zero (markerPulse_off (div_pos (mul_pos (by linarith) hw) hl) ht) c
  | inr l =>
    have hh : 0 < D.width k/(2*lane) := div_pos (D.width_pos _ le_rfl) (by positivity)
    have hd : 0 ≤ (7/4:ℝ)*T*(D.width k/(2*lane)) := by positivity [show 0 < T by linarith]
    change val (scale _ _) c t=0
    rw [val_scale,val_zero (leafPulse_off hh.le hd ht) c,mul_zero]

theorem patch_spatial_margin (D : ScoreDesign k S) {T lane : ℝ} (hT : 1 ≤ T) (hl : 0 < lane)
    {p : Patch D} {t x : ℝ} (ha : active D T lane p t) (hd : |x-chart lane t| ≤ patchWidth D p/8) :
    x ∈ band D T p := by
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
  cases p with
  | inl m =>
    obtain ⟨l,j,hm⟩ := marker_witness D m
    have hw : 0 < D.width m.val.1 := hm ▸ D.width_pos _ j.isLt.le
    have a := (marker_clock (T:=T) (w:=D.width m.val.1) hl).mp ha
    change m.val.2-5*T*D.width m.val.1 ≤ x ∧ x ≤ m.val.2+7*T*D.width m.val.1
    simp only [patchWidth] at hd₁ hd₂
    constructor <;> nlinarith [a.1,a.2,mul_nonneg (sub_nonneg.mpr hT) hw.le]
  | inr l =>
    let m := D.daughter l k
    let w := D.width k
    let h := w/(2*lane)
    have hw : 0 < w := D.width_pos k le_rfl
    change crossing lane m-h/2 ≤ t ∧ t ≤ crossing lane m-h/2+2*((7/4:ℝ)*T*h)+h at ha
    have h₁ := mul_le_mul_of_nonneg_left ha.1 hl.le
    have h₂ := mul_le_mul_of_nonneg_left ha.2 hl.le
    have he : 2*lane*h=w := by dsimp [h]; field_simp
    have he' : 2*lane*(T*h)=T*w := by rw [← he]; ring
    have hx := chart_difference hl m t
    change -(w/8) ≤ x-chart lane t at hd₁
    change x-chart lane t ≤ w/8 at hd₂
    change m-2*T*w ≤ x ∧ x ≤ m+5*T*w
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hT) hw.le]

theorem patchWidth_pos (D : ScoreDesign k S) (p : Patch D) : 0 < patchWidth D p := by
  cases p with
  | inr l => exact D.width_pos _ le_rfl
  | inl m =>
    obtain ⟨l,j,hm⟩ := marker_witness D m
    change 0 < D.width m.val.1; rw [hm]; exact D.width_pos _ j.isLt.le

theorem inactive_plain (D : ScoreDesign k S) {T lane : ℝ} (hT : 1 ≤ T) (hl : 0 < lane) (v : Fin S → ℝ)
    (c : Component) {t : ℝ} (h : ∀ p, ¬active D T lane p t) : val (localPass D T lane v) c t=val (nominal lane) c t := by
  simp only [localPass_val,fun p => patch_inactive D hT hl (h p) c,mul_zero,Finset.sum_const_zero,add_zero]

structure OuterSettings (D : ScoreDesign k S) (T lo root lane : ℝ) : Prop extends LaneSettings D T lo root lane where
  displacement : ∀ (c : Patch D) t, |(patchPath D T lane c).displacement t| ≤ patchWidth D c/8
  speed : ∀ (c : Patch D) t, |(patchPath D T lane c).speed t| ≤ 1/1000

theorem OuterSettings.active_position {D : ScoreDesign k S} {T lo root lane : ℝ} (s : OuterSettings D T lo root lane)
    {p : Patch D} {t : ℝ} (ha : active D T lane p t) (v : Fin S → ℝ) (hv : ∀ l, |v l| ≤ 1) :
    let L := localPass D T lane v
    chart lane t ∈ band D T p ∧ L.displacement t ∈ band D T p ∧
      |L.displacement t-chart lane t| ≤ patchWidth D p/8 ∧
      |L.speed t/2-lane| ≤ 1/2000 := by
  have hh : chart lane t ∈ band D T p := patch_spatial_margin D s.margin s.lane_pos ha (by rw [sub_self,abs_zero]; positivity [patchWidth_pos D p])
  have ht := chart_central s.lane_pos (Ioo_subset_Icc_self (s.root_inside (s.geometry.bounds _ hh)))
  have hn := nominal_pass ht lane
  let L := localPass D T lane v
  have hval : |patchValue D v p| ≤ 1 := by cases p <;> simp [patchValue,hv]
  have pos : L.displacement t = chart lane t+patchValue D v p*(patchPath D T lane p).displacement t := by
    exact (localPass_at s.geometry s.margin s.lane_pos v .pos p hh).trans (by rw [show val (nominal lane) .pos t=chart lane t from hn.1]; rfl)
  have vel : L.speed t = 2*lane+patchValue D v p*(patchPath D T lane p).speed t := by
    exact (localPass_at s.geometry s.margin s.lane_pos v .speed p hh).trans (by rw [show val (nominal lane) .speed t=2*lane from hn.2]; rfl)
  have shift : |L.displacement t-chart lane t| ≤ patchWidth D p/8 := by
    rw [pos,add_sub_cancel_left,abs_mul]
    simpa only [one_mul] using mul_le_mul hval (s.displacement p t) (abs_nonneg _) zero_le_one
  refine ⟨hh,patch_spatial_margin D s.margin s.lane_pos ha shift,shift,?_⟩
  change |L.speed t/2-lane| ≤ _
  rw [vel,show (2*lane+patchValue D v p*(patchPath D T lane p).speed t)/2-lane=patchValue D v p*(patchPath D T lane p).speed t/2 by ring,
    abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [mul_le_mul hval (s.speed p t) (abs_nonneg _) zero_le_one]

/-- A genuine positive velocity visit to a central root site must occur in
the intended central passage. Its velocity identifies the cycle lane. -/
theorem OuterSettings.positive_visit {D : ScoreDesign k S} {T lo root lane : ℝ} (s : OuterSettings D T lo root lane)
    (v : Fin S → ℝ) (hv : ∀ l, |v l| ≤ 1) {t : ℝ}
    (hx : (localPass D T lane v).displacement t ∈ Icc lo (lo+root)) (hs : 0 < (localPass D T lane v).speed t) :
    t ∈ Icc (4/3:ℝ) (7/3) ∧ |(localPass D T lane v).speed t/2-lane| ≤ 1/2000 := by
  by_cases ha : ∃ p, active D T lane p t
  · obtain ⟨p,ha⟩ := ha
    have H := s.active_position ha v hv
    exact ⟨chart_central s.lane_pos (Ioo_subset_Icc_self (s.root_inside (s.geometry.bounds _ H.1))),H.2.2.2⟩
  · push_neg at ha
    have hp := inactive_plain D s.margin s.lane_pos v .pos ha
    have hv := inactive_plain D s.margin s.lane_pos v .speed ha
    change (localPass D T lane v).displacement t=(nominal lane).displacement t at hp
    change (localPass D T lane v).speed t=(nominal lane).speed t at hv
    rw [hp] at hx; rw [hv] at hs ⊢
    have ht := nominal_positive_pass s.lane_pos (abs_lt.mpr (s.root_inside hx)) hs
    rw [(nominal_pass ht lane).2]
    exact ⟨ht,by norm_num⟩

end PredictiveMemory.CubicExperiment.Calendar
