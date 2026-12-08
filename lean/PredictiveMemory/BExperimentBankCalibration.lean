import PredictiveMemory.BExperimentBankExecution
import PredictiveMemory.BExperimentBankCoreTimes

/-! Exact readout and position calibration on the moving cores of the actual
fixed-clock pass. The common read can choose a discontinuous sign. -/
noncomputable section
open Real Set
namespace PredictiveMemory.CubicExperiment.Calendar
open PreparedPath
variable {k S : ℕ}

theorem nominal_acc_middle {t : ℝ} (ht : t ∈ Ioo (4/3:ℝ) (7/3)) (lane : ℝ) :
    (nominal lane).acceleration t=0 := by
  change 6*lane*((-1)*(burst 0 _).acceleration t+((burst (2/3) _).acceleration t+
    ((-1)*(burst (7/3) _).acceleration t+(burst (10/3) _).acceleration t)))=0
  have hn (a b : ℝ) (hm : t ∉ Ioc a (a+b)) (hb : 0 ≤ b) : (burst a b).acceleration t=0 := by
    rw [burst_acceleration hb,if_neg hm]
  rw [hn 0 (1/3) (fun h => by linarith [h.2,ht.1]) (by norm_num),
    hn (2/3) (2/3) (fun h => by linarith [h.2,ht.1]) (by norm_num),
    hn (7/3) (2/3) (fun h => by linarith [h.1,ht.2]) (by norm_num),
    hn (10/3) (1/3) (fun h => by linarith [h.1,ht.2]) (by norm_num)]
  ring

private theorem middle {lane t : ℝ} (hl : 0 < lane) (hx : chart lane t ∈ Ioo (-lane) lane) :
    t ∈ Ioo (4/3:ℝ) (7/3) := by
  obtain ⟨a,b⟩ := hx; unfold chart at a b
  constructor <;> by_contra! h <;> nlinarith [mul_le_mul_of_nonneg_left h hl.le]

private theorem abs_band {x m w T : ℝ} (hT : 1 ≤ T) (hw : 0 < w) (hx : |x-m| ≤ w/32) :
    x ∈ Icc (m-2*T*w) (m+2*T*w) := by
  constructor <;> nlinarith [(abs_le.mp hx).1,(abs_le.mp hx).2,mul_nonneg (sub_nonneg.mpr hT) hw.le]

/-- A marker core realizes the exact affine parent reference for every entry
array. The velocity error has the same magnitude as the position error. -/
theorem marker_core {D : ScoreDesign k S} {T lo root lane : ℝ} (hD : PatchGeometry D T lo root)
    (hT : 1 ≤ T) (hl : 0 < lane) (hsite : Icc lo (lo+root) ⊆ Ioo (-lane) lane)
    (v : Fin S → ℝ) (l : Fin S) (j : Fin k) {t : ℝ} (hx : |chart lane t-D.marker l j| ≤ D.width j/32)
    (hshift : |(markerPulse lane (crossing lane (D.marker l j)) (T*D.width j/lane)).displacement t| ≤ D.width j/8) :
    let p := localPass D T lane v
    |p.displacement t-D.marker l j| ≤ D.width j/4 ∧
      |p.speed t/2-lane| ≤ D.width j/4 ∧ p.displacement t+p.speed t/2=D.marker l j+lane := by
  let m := D.marker l j
  let w := D.width j
  let e : ↥(markerSet D) := ⟨(j.val,m),marker_mem D l j⟩
  have hw : 0 < w := D.width_pos j j.isLt.le
  have hTw : 0 < T*w := mul_pos (by linarith) hw
  obtain ⟨ha,hb⟩ := abs_band hT hw hx
  have H : chart lane t ∈ band D T (.inl e) := by
    change m-5*T*w ≤ _ ∧ _ ≤ m+7*T*w
    constructor <;> dsimp only [m,w] at * <;> nlinarith
  let patch := markerPulse lane (crossing lane m) (T*w/lane)
  let p := localPass D T lane v
  have hpos : p.displacement t=(nominal lane).displacement t+patch.displacement t := by
    simpa [val,patchValue,patchPath,e,m,w,p,patch] using localPass_at hD hT hl v .pos (.inl e) H
  have hspeed : p.speed t=(nominal lane).speed t+patch.speed t := by
    simpa [val,patchValue,patchPath,e,m,w,p,patch] using localPass_at hD hT hl v .speed (.inl e) H
  have ht := middle hl (hsite (hD.bounds _ H))
  obtain ⟨hp,hv⟩ := nominal_pass (Ioo_subset_Icc_self ht) lane
  have href : p.displacement t+p.speed t/2=m+lane := by
    rw [hpos,hspeed]
    apply markerPulse_reference (div_pos hTw hl) (marker_plateau hl (abs_le.mpr ⟨by linarith,by linarith⟩))
    · rw [hp]
      change chart lane t=m+2*lane*(t-crossing lane m)
      linarith [chart_difference hl m t]
    · exact hv
  have hs : |p.displacement t-m| ≤ w/4 := by
    rw [hpos,hp,show 2*lane*(t-11/6)+patch.displacement t-m=(chart lane t-m)+patch.displacement t by unfold chart; ring]
    exact (abs_add_le ..).trans (by change |chart lane t-m|+|patch.displacement t| ≤ w/4; linarith)
  refine ⟨hs,?_,href⟩
  change |p.speed t/2-lane| ≤ w/4
  rw [show p.speed t/2-lane= -(p.displacement t-m) by linarith,abs_neg]
  exact hs

theorem bridge_core {D : ScoreDesign k S} {T lo root lane : ℝ} (hD : PatchGeometry D T lo root)
    (hT : 1 ≤ T) (hl : 0 < lane) (hsite : Icc lo (lo+root) ⊆ Ioo (-lane) lane)
    (v : Fin S → ℝ) (l : Fin S) (j : Fin k) {t : ℝ} (hx : |chart lane t-D.bridge l j| ≤ D.width j/32) :
    let p := localPass D T lane v
    p.displacement t=chart lane t ∧ p.speed t/2=lane := by
  have h := hD.bridge l j (abs_band hT (D.width_pos _ j.isLt.le) hx)
  obtain ⟨hp,hv⟩ := nominal_pass (Ioo_subset_Icc_self (middle hl (hsite h.1))) lane
  have hs := localPass_plain D hT hl v .speed h.2
  change (localPass D T lane v).speed t=(nominal lane).speed t at hs
  exact ⟨(localPass_plain D hT hl v .pos h.2).trans hp,by rw [hs,hv]; ring⟩

/-- The actual leaf mark is its independently chosen entry divided by ten.
The first positive burst lies strictly before either of its compensators. -/
theorem leaf_core {D : ScoreDesign k S} {T lo root lane : ℝ} (hD : PatchGeometry D T lo root)
    (hT : 1 ≤ T) (hl : 0 < lane) (hsite : Icc lo (lo+root) ⊆ Ioo (-lane) lane)
    (v : Fin S → ℝ) (hv : ∀ l, |v l| ≤ 1) (l : Fin S) {t : ℝ}
    (hx : |chart lane t-D.daughter l k| ≤ D.width k/32)
    (hsmall : (D.width k/(2*lane))^2/5 ≤ D.width k/8) :
    let p := localPass D T lane v
    |p.displacement t-D.daughter l k| ≤ D.width k/4 ∧
      |p.speed t/2-lane| ≤ D.width k/(20*lane) ∧ p.acceleration t=v l/10 := by
  let m := D.daughter l k
  let w := D.width k
  let h := w/(2*lane)
  let a := crossing lane m-h/2
  let d := (7/4:ℝ)*T*h
  let P := leafPulse a h d
  let p := localPass D T lane v
  have hw : 0 < w := D.width_pos k le_rfl
  have hpos : 0 < h := div_pos hw (by positivity)
  have hd : h ≤ d := by dsimp [d]; nlinarith [mul_nonneg (sub_nonneg.mpr hT) hpos.le]
  have hTw : 0 < T*w := mul_pos (by linarith) hw
  obtain ⟨ha,hb⟩ := abs_band hT hw hx
  have H : chart lane t ∈ band D T (.inr l) := by
    change m-2*T*w ≤ _ ∧ _ ≤ m+5*T*w; exact ⟨ha,by dsimp [m,w] at *; nlinarith⟩
  have ht := middle hl (hsite (hD.bounds _ H))
  obtain ⟨hp,hs⟩ := nominal_pass (Ioo_subset_Icc_self ht) lane
  have e : 2*lane*h=w := by dsimp [h]; field_simp
  have h' : t ∈ Ioc a (a+h) := by
    have hdiff := chart_difference hl m t
    obtain ⟨hs₁,hs₂⟩ := abs_le.mp hx
    change -(w/32) ≤ chart lane t-m at hs₁
    change chart lane t-m ≤ w/32 at hs₂
    dsimp only [a]
    constructor
    · by_contra! he; nlinarith [mul_le_mul_of_nonneg_left he hl.le]
    · by_contra! he; nlinarith [mul_lt_mul_of_pos_left he hl]
  have off := leafPulse_before (a:=a) hpos.le (hpos.le.trans hd) le_rfl
  have bound := state_on_window P (Ioc_subset_Icc_self h') off.1 off.2.1
    (fun q _ => leafPulse_acceleration (a:=a) (d:=d) (t:=q) hpos.le)
  simp only [add_sub_cancel_left] at bound
  have hh (c : Component) : val p c t=val (nominal lane) c t+(v l/10)*val P c t := by
    have hc := localPass_at hD hT hl v c (.inr l) H
    change val p c t=val (nominal lane) c t+v l*val (scale (1/10) P) c t at hc
    rw [val_scale] at hc; linarith only [hc]
  have hν : |v l/10| ≤ 1/10 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<10)]; linarith [hv l]
  have hshift := mul_le_mul hν bound.1 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/10)
  have hvel := mul_le_mul hν bound.2 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/10)
  rw [← abs_mul] at hshift hvel
  change |p.displacement t-m| ≤ w/4 ∧ |p.speed t/2-lane| ≤ w/(20*lane) ∧ p.acceleration t=v l/10
  refine ⟨?_,?_,?_⟩
  · rw [show p.displacement t=(nominal lane).displacement t+(v l/10)*P.displacement t from hh .pos,hp,
      show 2*lane*(t-11/6)+v l/10*P.displacement t-m=chart lane t-m+v l/10*P.displacement t by unfold chart; ring]
    apply (abs_add_le ..).trans
    change h^2/5 ≤ w/8 at hsmall; change |chart lane t-m| ≤ w/32 at hx
    linarith
  · rw [show p.speed t=(nominal lane).speed t+(v l/10)*P.speed t from hh .speed,hs,
      show (2*lane+v l/10*P.speed t)/2-lane=(v l/10*P.speed t)/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [show w/(20*lane)=h/10 by dsimp [h]; ring]
    linarith
  · rw [show p.acceleration t=(nominal lane).acceleration t+(v l/10)*P.acceleration t from hh .acc,
      nominal_acc_middle ht,show P.acceleration t=1 from leafPulse_payload hpos hd h']
    ring

end PredictiveMemory.CubicExperiment.Calendar
