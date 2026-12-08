import PredictiveMemory.BExperimentBankOuter

/-! Classification of all appreciable visits on a bank pass, including the
unpulsed part outside the positive core. Neither compensator has the wrong
sign inside the spatial gate selected by the leaf. -/
noncomputable section
open Real Set
namespace PredictiveMemory.CubicExperiment.Calendar
open PreparedPath
variable {k S : ℕ}

private theorem central_strict {lane t : ℝ} (hl : 0 < lane) (hx : chart lane t ∈ Ioo (-lane) lane) :
    t ∈ Ioo (4/3:ℝ) (7/3) := by
  obtain ⟨a,b⟩ := hx; unfold chart at a b
  constructor <;> by_contra! h <;> nlinarith [mul_le_mul_of_nonneg_left h hl.le]

theorem OuterSettings.visit_band {D : ScoreDesign k S} {T lo root lane : ℝ} (s : OuterSettings D T lo root lane)
    (v : Fin S → ℝ) (hv : ∀ l, |v l| ≤ 1) {p : Patch D} {t : ℝ}
    (hx : (localPass D T lane v).displacement t ∈ band D T p) (hs : 0 < (localPass D T lane v).speed t) :
    chart lane t ∈ band D T p ∧ t ∈ Ioo (4/3:ℝ) (7/3) ∧
      |(localPass D T lane v).displacement t-chart lane t| ≤ patchWidth D p/8 := by
  by_cases ha : ∃ q, active D T lane q t
  · obtain ⟨q,hq⟩ := ha
    have h := s.active_position hq v hv
    have he := s.geometry.disjoint q p h.2.1 hx
    subst p
    exact ⟨h.1,central_strict s.lane_pos (s.root_inside (s.geometry.bounds _ h.1)),h.2.2.1⟩
  · push_neg at ha
    have hp := inactive_plain D s.margin s.lane_pos v .pos ha
    change (localPass D T lane v).displacement t=(nominal lane).displacement t at hp
    have ht := s.positive_visit v hv (s.geometry.bounds p hx) hs
    have he : (localPass D T lane v).displacement t=chart lane t := hp.trans (nominal_pass ht.1 lane).1
    rw [he] at hx ⊢
    exact ⟨hx,central_strict s.lane_pos (s.root_inside (s.geometry.bounds _ hx)),by rw [sub_self,abs_zero]; positivity [patchWidth_pos D p]⟩

/-- All marker times admitted by the order-T spatial gate produce the exact
reference. No assumption places the time inside the smaller core rectangle. -/
theorem OuterSettings.marker_visit {D : ScoreDesign k S} {T lo root lane : ℝ} (s : OuterSettings D T lo root lane)
    (v : Fin S → ℝ) (hv : ∀ l, |v l| ≤ 1) (l : Fin S) (j : Fin k) {t : ℝ}
    (hx : |(localPass D T lane v).displacement t-D.marker l j| ≤ T*D.width j) (hs : 0 < (localPass D T lane v).speed t) :
    (localPass D T lane v).displacement t+(localPass D T lane v).speed t/2=D.marker l j+lane := by
  let L := localPass D T lane v
  let m : ↥(markerSet D) := ⟨(j.val,D.marker l j),marker_mem D l j⟩
  have hw := D.width_pos j j.isLt.le
  have hTw : 0 < T*D.width j := mul_pos (by linarith [s.margin]) hw
  have hb : L.displacement t ∈ band D T (.inl m) := by
    change D.marker l j-5*T*D.width j ≤ _ ∧ _ ≤ D.marker l j+7*T*D.width j
    change |L.displacement t-D.marker l j| ≤ _ at hx
    constructor <;> nlinarith [(abs_le.mp hx).1,(abs_le.mp hx).2]
  obtain ⟨hc,ht,hd⟩ := s.visit_band v hv hb hs
  have hn := nominal_pass (Ioo_subset_Icc_self ht) lane
  have diff : |chart lane t-D.marker l j| ≤ 2*T*D.width j := by
    apply (abs_sub_le _ (L.displacement t) _).trans
    rw [abs_sub_comm]
    change |L.displacement t-chart lane t| ≤ D.width j/8 at hd
    change |L.displacement t-D.marker l j| ≤ _ at hx
    nlinarith [mul_nonneg (sub_nonneg.mpr s.margin) hw.le]
  have hp := localPass_at s.geometry s.margin s.lane_pos v .pos (.inl m) hc
  have hs' := localPass_at s.geometry s.margin s.lane_pos v .speed (.inl m) hc
  simp only [val,patchPath,patchValue,one_mul] at hp hs'
  rw [hp,hs']
  apply markerPulse_reference (div_pos hTw s.lane_pos) (marker_plateau s.lane_pos diff)
  · rw [hn.1]
    change chart lane t=_
    linarith [chart_difference s.lane_pos (D.marker l j) t]
  · exact hn.2

theorem OuterSettings.bridge_visit {D : ScoreDesign k S} {T lo root lane : ℝ} (s : OuterSettings D T lo root lane)
    (v : Fin S → ℝ) (hv : ∀ l, |v l| ≤ 1) (l : Fin S) (j : Fin k) {t : ℝ}
    (hx : |(localPass D T lane v).displacement t-D.bridge l j| ≤ T*D.width j) (hs : 0 < (localPass D T lane v).speed t) :
    (localPass D T lane v).speed t/2=lane := by
  have hw := mul_pos (show 0 < T by linarith [s.margin]) (D.width_pos j j.isLt.le)
  obtain ⟨hr,dis⟩ := s.geometry.bridge l j (x:=(localPass D T lane v).displacement t)
    ⟨by nlinarith [(abs_le.mp hx).1],by nlinarith [(abs_le.mp hx).2]⟩
  have ha (p) : ¬active D T lane p t := fun h => dis p (s.active_position h v hv).2.1
  have h := inactive_plain D s.margin s.lane_pos v .speed ha
  have ht := s.positive_visit v hv hr hs
  change (localPass D T lane v).speed t=(nominal lane).speed t at h
  rw [h,(nominal_pass ht.1 lane).2]; ring

/-- A selected leaf mark belongs to the first payload burst or vanishes.
The two compensations are too far along the positive pass to enter this gate. -/
theorem OuterSettings.leaf_visit {D : ScoreDesign k S} {T lo root lane : ℝ} (s : OuterSettings D T lo root lane)
    (v : Fin S → ℝ) (hv : ∀ l, |v l| ≤ 1) (l : Fin S) {t : ℝ}
    (hx : |(localPass D T lane v).displacement t-D.daughter l k| ≤ T*D.width k) (hs : 0 < (localPass D T lane v).speed t) :
    (localPass D T lane v).acceleration t=0 ∨ (localPass D T lane v).acceleration t=v l/10 := by
  let L := localPass D T lane v
  let w := D.width k
  let m := D.daughter l k
  let h := w/(2*lane)
  let d := (7/4:ℝ)*T*h
  let a := crossing lane m-h/2
  have hw : 0 < w := D.width_pos k le_rfl
  have hTw : 0 < T*w := mul_pos (by linarith [s.margin]) hw
  have hb : L.displacement t ∈ band D T (.inr l) := by
    change m-2*T*w ≤ _ ∧ _ ≤ m+5*T*w
    change |L.displacement t-m| ≤ T*w at hx
    constructor <;> nlinarith [(abs_le.mp hx).1,(abs_le.mp hx).2]
  obtain ⟨hc,ht,hd⟩ := s.visit_band v hv hb hs
  have ha := localPass_at s.geometry s.margin s.lane_pos v .acc (.inr l) hc
  change L.acceleration t=(nominal lane).acceleration t+v l*((1/10)*(leafPulse a h d).acceleration t) at ha
  rw [nominal_acc_middle ht,zero_add] at ha
  have he : 2*lane*h=w := by dsimp [h]; field_simp [s.lane_pos.ne']
  have he' : 2*lane*(T*h)=T*w := by rw [← he]; ring
  have hh : 0 < h := div_pos hw (by positivity [s.lane_pos])
  have hnear : chart lane t-m ≤ T*w+w/8 := by
    change |L.displacement t-chart lane t| ≤ w/8 at hd
    change |L.displacement t-m| ≤ T*w at hx
    linarith [(abs_le.mp hd).1,(abs_le.mp hx).2]
  have htime : t ≤ a+d := by
    have diff := chart_difference s.lane_pos m t
    dsimp [a,d]
    by_contra! hbad
    nlinarith [mul_lt_mul_of_pos_left hbad s.lane_pos,mul_nonneg (sub_nonneg.mpr s.margin) hw.le]
  have hd₁ : 0 ≤ d := by dsimp [d]; positivity [show 0 < T by linarith [s.margin]]
  have H₁ : t ∉ Ioc (a+d) (a+d+h) := fun H => htime.not_gt H.1
  have H₂ : t ∉ Ioc (a+2*d) (a+2*d+h) := fun H => by linarith [H.1]
  have eq : (leafPulse a h d).acceleration t=(if t ∈ Ioc a (a+h) then 1 else 0) := by
    change (burst a h).acceleration t+((-2)*(burst (a+d) h).acceleration t+(burst (a+2*d) h).acceleration t)=_
    rw [burst_acceleration hh.le,burst_acceleration hh.le,burst_acceleration hh.le,if_neg H₁,if_neg H₂]; ring
  rw [eq] at ha
  split_ifs at ha with H
  · right; change L.acceleration t=_; linarith
  · left; change L.acceleration t=_; linarith

end PredictiveMemory.CubicExperiment.Calendar
