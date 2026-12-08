import PredictiveMemory.BExperimentCycleMagnitude

/-! The two final acceleration coefficients of a compact marker remain
bounded as its plateau shrinks. Their limits pay for the physical input margin. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped NNReal Topology
namespace PredictiveMemory.CubicExperiment.PreparedPath

private def remainder (h : ℝ) := (exp (-4*h)-(1-4*h+8*h^2))/h^2

private theorem remainder_small : Tendsto remainder (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hc : Tendsto (fun h : ℝ => 16*h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(16:ℝ))).mul (tendsto_id (x:=𝓝[>] (0:ℝ)) |>.mono_right nhdsWithin_le_nhds)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ hc)
  filter_upwards [self_mem_nhdsWithin, (show ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), h < 1/4 from
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num)))] with h h₀ h₁
  have hh : 0 < h := h₀
  have ha : |(-4*h)| ≤ 1 := by rw [abs_of_neg (by linarith)]; linarith
  have hx := Real.exp_bound ha (by decide : 0 < 3)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.factorial_succ,Nat.factorial_zero] at hx
  norm_num at hx
  rw [Real.norm_eq_abs,remainder,abs_div,abs_of_nonneg (sq_nonneg h),div_le_iff₀ (by positivity)]
  rw [abs_of_pos hh,show -(4*h) = -4*h by ring,
    show 1+ -4*h+(4*h)^2/2 = 1-4*h+8*h^2 by ring] at hx
  exact hx.trans (by nlinarith [pow_pos hh 3])

private def primeAccel (lane h : ℝ) := 4*lane/(1+h)
private def primeSpeed (lane h : ℝ) := 2*lane+primeAccel lane h*h
private def endX (lane h : ℝ) :=
  (5/2:ℝ)*primeAccel lane h+primeSpeed lane h*(-4-remainder h/2)
private def endV (lane h : ℝ) :=
  primeAccel lane h+primeSpeed lane h*(-4+h*(8+remainder h))

private theorem end_values (lane τ : ℝ) {h : ℝ} (hh : 0 < h) :
    (markerCore lane τ h).displacement (τ+h) = h^2*endX lane h ∧
      (markerCore lane τ h).speed (τ+h) = h*endV lane h := by
  have h₁ : τ-2*h+h ≤ τ+h := by linarith
  have ⟨hx,hv⟩ := burst_tail hh.le h₁
  have ⟨hx',hv'⟩ := brake_before (le_refl (τ+h))
  have hb₁ : (brake (τ-h)).displacement (τ+h) = (1-exp (-4*h))/2-2*h := by
    change (1/2:ℝ)*(1-exp (-2*max ((τ+h)-(τ-h)) 0))-max ((τ+h)-(τ-h)) 0 = _
    rw [show (τ+h)-(τ-h)=2*h by ring,max_eq_left (by linarith),show (-2:ℝ)*(2*h)= -4*h by ring]
    ring
  have hb₂ : (brake (τ-h)).speed (τ+h) = exp (-4*h)-1 := by
    change exp (-2*max ((τ+h)-(τ-h)) 0)-1 = _
    rw [show (τ+h)-(τ-h)=2*h by ring,max_eq_left (by linarith),show (-2:ℝ)*(2*h)= -4*h by ring]
  simp only [markerCore,add,scale,stopBrake,hx,hv,hx',hv',hb₁,hb₂,mul_zero,add_zero]
  unfold endX endV primeSpeed primeAccel remainder
  constructor <;> field_simp <;> ring

private theorem end_limits (lane : ℝ) :
    Tendsto (endX lane) (𝓝[>] (0:ℝ)) (𝓝 (2*lane)) ∧
      Tendsto (endV lane) (𝓝[>] (0:ℝ)) (𝓝 (-4*lane)) := by
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hc : Tendsto (primeAccel lane) (𝓝[>] (0:ℝ)) (𝓝 (4*lane)) := by
    simpa [primeAccel] using (tendsto_const_nhds (x:=4*lane)).div (tendsto_const_nhds (x:=(1:ℝ)) |>.add hid) (by norm_num)
  have hw : Tendsto (primeSpeed lane) (𝓝[>] (0:ℝ)) (𝓝 (2*lane)) := by
    simpa [primeSpeed] using (tendsto_const_nhds (x:=2*lane)).add (hc.mul hid)
  constructor
  · convert (((tendsto_const_nhds (x:=(5/2:ℝ))).mul hc).add (hw.mul ((tendsto_const_nhds (x:=(-4:ℝ))).sub
      (remainder_small.div_const 2)))) using 2; ring
  · convert hc.add (hw.mul ((tendsto_const_nhds (x:=(-4:ℝ))).add (hid.mul ((tendsto_const_nhds (x:=(8:ℝ))).add remainder_small)))) using 2; ring

/-- Actual acceleration amplitudes used in the two compensation slots after
a marker tend to 4*lane and 0, independently of the marker time. -/
private theorem parking_limits (lane : ℝ) :
    Tendsto (fun h => -endX lane h-3*endV lane h/2) (𝓝[>] (0:ℝ)) (𝓝 (4*lane)) ∧
      Tendsto (fun h => endX lane h + endV lane h/2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨hx,hv⟩ := end_limits lane
  exact ⟨by convert hx.neg.sub (((tendsto_const_nhds (x:=(3:ℝ))).mul hv).div_const 2) using 2; ring,
    by convert hx.add (hv.div_const 2) using 2; ring⟩


private theorem brake_acc (a t : ℝ) :
    (brake a).acceleration t = if a < t then -2*exp (-2*(t-a)) else 0 := by
  change -2*exp (-2*max (t-a) 0)*(if a < t then 1 else 0) = _
  by_cases h : a < t
  · simp [h,max_eq_left (sub_nonneg.mpr h.le)]
  · simp [h]

private theorem stopBrake_acc {a b : ℝ} (ha : a ≤ b) (t : ℝ) :
    (stopBrake a b).acceleration t = if t ∈ Ioc a b then -2*exp (-2*(t-a)) else 0 := by
  simp only [stopBrake,add,scale,brake_acc,mem_Ioc]
  by_cases hb : b < t
  · have hex : exp (-2*(t-a)) = exp (-2*(b-a))*exp (-2*(t-b)) := by rw [← exp_add]; congr 1; ring
    rw [if_pos (ha.trans_lt hb),if_pos hb,if_neg (by simp [hb.not_ge]),hex]
    ring
  · have h' := le_of_not_gt hb
    by_cases h : a < t <;> simp [h,hb,h']

private theorem parking_bound {lane : ℝ} (hl : 0 < lane) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ τ : ℝ,
      let p := markerCore lane τ h
      let x := p.displacement (τ+h)
      let v := p.speed (τ+h)
      |-x/h^2-3*v/(2*h)| ≤ (9/2)*lane ∧ |x/h^2+v/(2*h)| ≤ (9/2)*lane := by
  obtain ⟨ha,hb⟩ := parking_limits lane
  have hlim : |4*lane| < (9/2)*lane := by rw [abs_of_pos (by positivity)]; linarith
  have hlim' : |(0:ℝ)| < (9/2)*lane := by simp; positivity
  filter_upwards [self_mem_nhdsWithin,ha.abs.eventually (gt_mem_nhds hlim),
    hb.abs.eventually (gt_mem_nhds hlim')] with h hh h₁ h₂ τ
  have h₀ : 0 < h := hh
  dsimp only
  rw [(end_values lane τ h₀).1,(end_values lane τ h₀).2]
  constructor
  · convert h₁.le using 2; field_simp
  · convert h₂.le using 2; field_simp

private theorem markerPulse_acc {lane h : ℝ} (hh : 0 < h) (τ t : ℝ) :
    let c := primeAccel lane h
    let w := primeSpeed lane h
    let x := (markerCore lane τ h).displacement (τ+h)
    let v := (markerCore lane τ h).speed (τ+h)
    (markerPulse lane τ h).acceleration t =
      c*(if t ∈ Ioc (τ-2*h) (τ-h) then 1 else 0) +
      w*(if t ∈ Ioc (τ-h) (τ+h) then -2*exp (-2*(t-(τ-h))) else 0) +
      ((-x/h^2-3*v/(2*h))*(if t ∈ Ioc (τ+h) (τ+2*h) then 1 else 0) +
        (x/h^2+v/(2*h))*(if t ∈ Ioc (τ+2*h) (τ+3*h) then 1 else 0)) := by
  change (markerCore lane τ h).acceleration t+_ = _
  rw [show (markerCore lane τ h).acceleration t = primeAccel lane h*(burst (τ-2*h) h).acceleration t +
    primeSpeed lane h*(stopBrake (τ-h) (τ+h)).acceleration t from rfl,stopBrake_acc (by linarith) t,
    burst_acceleration hh.le]
  simp only [park,add,scale,burst_acceleration hh.le,
    show τ-2*h+h = τ-h by ring,show τ+h+h = τ+2*h by ring,show τ+2*h+h = τ+3*h by ring]

/-- The complete compact marker, including its two parking accelerations,
costs at most 4.5 times the lane speed. The threshold is independent of the
marker time and of the number of markers. -/
theorem marker_acceleration_bound {lane : ℝ} (hl : 0 < lane) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ τ t : ℝ, |(markerPulse lane τ h).acceleration t| ≤ (9/2)*lane := by
  filter_upwards [self_mem_nhdsWithin,parking_bound hl, show ∀ᶠ h : ℝ in 𝓝[>] 0, h < 1/16 from
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))] with h hh hp hs τ t
  have h₀ : 0 < h := hh
  have hc : 0 ≤ primeAccel lane h := by unfold primeAccel; positivity
  have hc' : primeAccel lane h ≤ 4*lane := by
    rw [primeAccel,div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hl.le h₀.le]
  have hw : 0 ≤ primeSpeed lane h := by unfold primeSpeed; positivity
  have hw' : primeSpeed lane h ≤ (9/4)*lane := by
    unfold primeSpeed
    nlinarith [mul_le_mul hc' hs.le h₀.le (by positivity : 0 ≤ 4*lane)]
  have ⟨hA,hB⟩ := hp τ
  rw [markerPulse_acc h₀]
  by_cases h₁ : t ≤ τ-2*h
  · have hpre : t ∉ Ioc (τ-2*h) (τ-h) := fun H => H.1.not_ge h₁
    have hcore : t ∉ Ioc (τ-h) (τ+h) := fun H => by linarith [H.1]
    have hpark : t ∉ Ioc (τ+h) (τ+2*h) := fun H => by linarith [H.1]
    have hend : t ∉ Ioc (τ+2*h) (τ+3*h) := fun H => by linarith [H.1]
    simp [hpre,hcore,hpark,hend]; positivity
  by_cases h₂ : t ≤ τ-h
  · have hpre : t ∈ Ioc (τ-2*h) (τ-h) := ⟨lt_of_not_ge h₁,h₂⟩
    have hcore : t ∉ Ioc (τ-h) (τ+h) := fun H => H.1.not_ge h₂
    have hpark : t ∉ Ioc (τ+h) (τ+2*h) := fun H => by linarith [H.1]
    have hend : t ∉ Ioc (τ+2*h) (τ+3*h) := fun H => by linarith [H.1]
    simp [hpre,hcore,hpark,hend,abs_of_nonneg hc]; linarith
  by_cases h₃ : t ≤ τ+h
  · have hpre : t ∉ Ioc (τ-2*h) (τ-h) := fun H => h₂ H.2
    have hcore : t ∈ Ioc (τ-h) (τ+h) := ⟨lt_of_not_ge h₂,h₃⟩
    have hpark : t ∉ Ioc (τ+h) (τ+2*h) := fun H => H.1.not_ge h₃
    have hend : t ∉ Ioc (τ+2*h) (τ+3*h) := fun H => by linarith [H.1]
    simp only [hpre,hcore,hpark,hend,if_true,if_false,mul_zero,zero_add,add_zero,abs_mul,abs_of_nonneg hw,
      abs_of_pos (exp_pos _)]
    norm_num
    have he : exp (-2*(t-(τ-h))) ≤ 1 := exp_le_one_iff.mpr (by linarith [hcore.1])
    simp only [neg_mul] at he
    nlinarith [mul_le_mul_of_nonneg_left he hw]
  have hpre : t ∉ Ioc (τ-2*h) (τ-h) := fun H => h₂ H.2
  have hcore : t ∉ Ioc (τ-h) (τ+h) := fun H => h₃ H.2
  by_cases h₄ : t ≤ τ+2*h
  · have hpark : t ∈ Ioc (τ+h) (τ+2*h) := ⟨lt_of_not_ge h₃,h₄⟩
    have hend : t ∉ Ioc (τ+2*h) (τ+3*h) := fun H => H.1.not_ge h₄
    simpa [hpre,hcore,hpark,hend] using hA
  have hpark : t ∉ Ioc (τ+h) (τ+2*h) := fun H => h₄ H.2
  by_cases h₅ : t ≤ τ+3*h
  · have hend : t ∈ Ioc (τ+2*h) (τ+3*h) := ⟨lt_of_not_ge h₄,h₅⟩
    simpa [hpre,hcore,hpark,hend] using hB
  have hend : t ∉ Ioc (τ+2*h) (τ+3*h) := fun H => h₅ H.2
  simp [hpre,hcore,hpark,hend]; positivity


theorem markerPulse_before {lane τ h t : ℝ} (hh : 0 < h) (ht : t ≤ τ-2*h) :
    (markerPulse lane τ h).displacement t=0 ∧ (markerPulse lane τ h).speed t=0 := by
  let p := markerCore lane τ h
  obtain ⟨h₁,h₂⟩ := burst_before hh.le ht
  obtain ⟨h₃,h₄⟩ := brake_before (by linarith : t ≤ τ-h)
  obtain ⟨h₅,h₆⟩ := brake_before (by linarith : t ≤ τ+h)
  obtain ⟨h₇,h₈⟩ := park_before (x:=p.displacement (τ+h)) (v:=p.speed (τ+h)) hh.le (by linarith : t ≤ τ+h)
  change p.displacement t + _=0 ∧ p.speed t + _=0
  rw [h₇,h₈]
  simp [p,markerCore,add,scale,stopBrake,h₁,h₂,h₃,h₄,h₅,h₆]

/-- The correction vanishes entirely outside its fixed support. -/
theorem markerPulse_off {lane τ h t : ℝ} (hh : 0 < h) (ht : t ∉ Icc (τ-2*h) (τ+3*h)) :
    (markerPulse lane τ h).displacement t=0 ∧ (markerPulse lane τ h).speed t=0 ∧
      (markerPulse lane τ h).acceleration t=0 := by
  have hpos : (markerPulse lane τ h).displacement t=0 ∧ (markerPulse lane τ h).speed t=0 := by
    rcases lt_or_ge t (τ-2*h) with h | h
    · exact markerPulse_before hh h.le
    · exact markerPulse_after hh (le_of_not_ge (fun hm => ht ⟨h,hm⟩))
  refine ⟨hpos.1,hpos.2,?_⟩
  have h₁ : t ∉ Ioc (τ-2*h) (τ-h) := fun H => ht ⟨H.1.le,by linarith [H.2]⟩
  have h₂ : t ∉ Ioc (τ-h) (τ+h) := fun H => ht ⟨by linarith [H.1],by linarith [H.2]⟩
  have h₃ : t ∉ Ioc (τ+h) (τ+2*h) := fun H => ht ⟨by linarith [H.1],by linarith [H.2]⟩
  have h₄ : t ∉ Ioc (τ+2*h) (τ+3*h) := fun H => ht ⟨by linarith [H.1],H.2⟩
  rw [markerPulse_acc hh]
  simp [h₁,h₂,h₃,h₄]

/-- The correction requires at most one quarter unit of input on both
physical lanes for sufficiently narrow plateaus, uniformly in clock time. -/
theorem marker_drive_bound {lane : ℝ} (hl : 0 < lane) (hl' : lane ≤ 1/20) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ τ t : ℝ, |(markerPulse lane τ h).drive t| ≤ 1/4 := by
  filter_upwards [marker_acceleration_bound hl,self_mem_nhdsWithin, show ∀ᶠ h : ℝ in 𝓝[>] 0, h < 1/1000 from
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))] with h hacc hh hs τ t
  have h₀ : 0 < h := hh
  by_cases ht : t ∈ Icc (τ-2*h) (τ+3*h)
  · obtain ⟨hx,hv⟩ := markerPulse_before (lane:=lane) (τ:=τ) h₀ le_rfl
    have hdrive := drive_on_window _ ht hx hv (fun q _ => hacc τ q)
    rw [show τ+3*h-(τ-2*h)=5*h by ring] at hdrive
    apply hdrive.trans
    have hsq : (5*h)^2 ≤ (1/200:ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc
      _ ≤ ((9/2:ℝ)*(1/20))*(1+3*(1/200)+2*(1/200)^2) := by
        apply mul_le_mul _ _ (by positivity) (by norm_num)
        · linarith
        · nlinarith
      _ ≤ _ := by norm_num
  · have hz : (markerPulse lane τ h).displacement t=0 ∧ (markerPulse lane τ h).speed t=0 := by
      rcases lt_or_ge t (τ-2*h) with h' | h'
      · exact markerPulse_before h₀ h'.le
      · exact markerPulse_after h₀ (le_of_not_ge (fun hm => ht ⟨h',hm⟩))
    simp only [drive,hz.1,hz.2,mul_zero,add_zero]
    linarith [hacc τ t]

end PredictiveMemory.CubicExperiment.PreparedPath
