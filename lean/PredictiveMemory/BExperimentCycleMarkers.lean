import PredictiveMemory.BExperimentCyclePulses

/-! Marker corrections on a fixed physical clock. The exponential segment
preserves position plus velocity exactly. Compensating the displacement and
speed of its affine continuation restores the unperturbed path. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped NNReal Topology
namespace PredictiveMemory.CubicExperiment.PreparedPath

private def decay (a t : ℝ) := exp (-2*max (t-a) 0)

private theorem decay_ac (a b c : ℝ) : AbsolutelyContinuousOnInterval (decay a) b c := by
  obtain ⟨K,hK⟩ := (show ContDiff ℝ 1 (fun t : ℝ => exp (-2*(t-a))) by fun_prop).contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_Icc (min b c) (max b c)) isCompact_Icc
  have hm : LipschitzWith 1 (fun t : ℝ => min t 1) := LipschitzWith.id.min_const 1
  have he : decay a = (fun t : ℝ => min t 1) ∘ (fun t : ℝ => exp (-2*(t-a))) := by
    funext t
    rcases le_total t a with h | h
    · simp only [decay,Function.comp_apply,max_eq_right (sub_nonpos.mpr h),mul_zero,exp_zero]
      exact (min_eq_right (one_le_exp_iff.mpr (by linarith))).symm
    · simp only [decay,Function.comp_apply,max_eq_left (sub_nonneg.mpr h)]
      exact (min_eq_left (exp_le_one_iff.mpr (by linarith))).symm
  rw [he]
  exact (hm.comp_lipschitzOnWith hK).absolutelyContinuousOnInterval

private theorem ac_const' (v a b : ℝ) : AbsolutelyContinuousOnInterval (fun _ => v) a b :=
  (LipschitzWith.const (α:=ℝ) v).lipschitzOnWith.absolutelyContinuousOnInterval

/-- A switch from constant speed to exponential braking; before a both
displacement and speed corrections are zero. -/
def brake (a : ℝ) : PreparedPath where
  displacement t := (1/2:ℝ)*(1-decay a t)-(hinge a).speed t
  speed t := decay a t-1
  acceleration t := -2*decay a t*(hinge a).acceleration t
  measurable_acceleration := (measurable_const.mul (show Continuous (decay a) by unfold decay; fun_prop).measurable).mul (hinge a).measurable_acceleration
  displacement_ac b c := (((ac_const' 1 b c).fun_sub (decay_ac a b c)).const_mul (1/2)).fun_sub ((hinge a).speed_ac b c)
  speed_ac b c := (decay_ac a b c).fun_sub (ac_const' 1 b c)
  displacement_deriv := by
    filter_upwards [volume.ae_ne a] with t ht
    rcases lt_or_gt_of_ne ht with h | h
    · have he : decay a t = 1 := by simp [decay,max_eq_right (sub_nonpos.mpr h.le)]
      rw [he,sub_self]
      apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds h] with s hs
      change (1/2:ℝ)*(1-decay a s)-max (s-a) 0 = 0
      simp [decay,max_eq_right (sub_nonpos.mpr hs.le)]
    · have hd := (((hasDerivAt_id t).sub_const a).const_mul (-2:ℝ)).exp
      have hx := (((hd.const_sub 1).const_mul (1/2:ℝ)).sub ((hasDerivAt_id t).sub_const a))
      have he : decay a t = exp (-2*(t-a)) := by simp [decay,max_eq_left (sub_nonneg.mpr h.le)]
      rw [he]
      have eqn : (fun s => (1/2:ℝ)*(1-decay a s)-(hinge a).speed s) =ᶠ[𝓝 t]
          (fun s => (1/2:ℝ)*(1-exp (-2*(s-a)))-(s-a)) := by
        filter_upwards [lt_mem_nhds h] with s hs
        change (1/2:ℝ)*(1-decay a s)-max (s-a) 0 = _
        rw [decay,max_eq_left (sub_nonneg.mpr hs.le)]
      apply HasDerivAt.congr_of_eventuallyEq _ eqn
      convert hx using 1
      dsimp; ring
  speed_deriv := by
    filter_upwards [volume.ae_ne a] with t ht
    rcases lt_or_gt_of_ne ht with h | h
    · change HasDerivAt (fun s => decay a s-1) (-2*decay a t*(if a < t then 1 else 0)) t
      rw [if_neg h.not_gt,mul_zero]
      apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds h] with s hs
      simp [decay,max_eq_right (sub_nonpos.mpr hs.le)]
    · have hd := (((hasDerivAt_id t).sub_const a).const_mul (-2:ℝ)).exp.sub_const 1
      change HasDerivAt (fun s => decay a s-1) (-2*decay a t*(if a < t then 1 else 0)) t
      rw [if_pos h,mul_one,decay,max_eq_left (sub_nonneg.mpr h.le)]
      have eqn : (fun s => decay a s-1) =ᶠ[𝓝 t] (fun s => exp (-2*(s-a))-1) := by
        filter_upwards [lt_mem_nhds h] with s hs
        simp [decay,max_eq_left (sub_nonneg.mpr hs.le)]
      apply HasDerivAt.congr_of_eventuallyEq _ eqn
      convert hd using 1
      dsimp; ring

/-- The brake's contribution to the marker reference is exactly linear,
including at the switch. Its two exponential terms cancel. -/
theorem brake_reference (a t : ℝ) :
    (brake a).displacement t + (brake a).speed t/2 = -max (t-a) 0 := by
  change (1/2:ℝ)*(1-decay a t)-max (t-a) 0 + (decay a t-1)/2 = _
  ring

/-- Start one duration h before the marker plateau with a constant
acceleration, then follow the cancelling exponential for two durations h. -/
def markerEntry (lane τ h : ℝ) : PreparedPath :=
  let c := 4*lane/(1+h)
  add (scale c (burst (τ-2*h) h)) (scale (2*lane+c*h) (brake (τ-h)))

/-- On the prepared plateau s+v is the marker center plus the lane speed.
A bridge on the original constant-velocity path therefore gives exactly the
reference required by every descendant, throughout both plateau windows. -/
theorem marker_reference {lane τ h t m : ℝ} (hh : 0 < h) (ht : τ-h ≤ t)
    (base : PreparedPath) (hx : base.displacement t = m+2*lane*(t-τ))
    (hv : base.speed t = 2*lane) :
    (add base (markerEntry lane τ h)).displacement t +
      (add base (markerEntry lane τ h)).speed t/2 = m+lane := by
  have hb := brake_reference (τ-h) t
  rw [max_eq_left (sub_nonneg.mpr ht)] at hb
  let c := 4*lane/(1+h)
  have hx' : (burst (τ-2*h) h).displacement t = (t-(τ-2*h))^2/2 - (t-(τ-2*h+h))^2/2 := by
    change (1/2:ℝ)*(max (t-(τ-2*h)) 0*max (t-(τ-2*h)) 0) + (-1)*((1/2:ℝ)*(max (t-(τ-2*h+h)) 0*max (t-(τ-2*h+h)) 0)) = _
    rw [max_eq_left (show 0 ≤ t-(τ-2*h) by linarith),max_eq_left (show 0 ≤ t-(τ-2*h+h) by linarith)]
    ring
  have hv' : (burst (τ-2*h) h).speed t = h := by
    change max (t-(τ-2*h)) 0 + (-1)*max (t-(τ-2*h+h)) 0 = _
    rw [max_eq_left (show 0 ≤ t-(τ-2*h) by linarith),max_eq_left (show 0 ≤ t-(τ-2*h+h) by linarith)]
    ring
  change base.displacement t + (c*(burst (τ-2*h) h).displacement t + (2*lane+c*h)*(brake (τ-h)).displacement t) +
    (base.speed t + (c*(burst (τ-2*h) h).speed t + (2*lane+c*h)*(brake (τ-h)).speed t))/2 = _
  rw [hx,hv,hx',hv']
  have hc : c*(1+h) = 4*lane := by dsimp [c]; field_simp
  linear_combination (2*lane+c*h)*hb + (h/2)*hc


theorem brake_before {a t : ℝ} (ht : t ≤ a) :
    (brake a).displacement t = 0 ∧ (brake a).speed t = 0 := by
  change (1/2:ℝ)*(1-decay a t)-max (t-a) 0=0 ∧ decay a t-1=0
  simp [decay,max_eq_right (sub_nonpos.mpr ht)]

theorem burst_before {a h t : ℝ} (hh : 0 ≤ h) (ht : t ≤ a) :
    (burst a h).displacement t = 0 ∧ (burst a h).speed t = 0 := by
  change (1/2:ℝ)*(max (t-a) 0*max (t-a) 0) + (-1)*((1/2:ℝ)*(max (t-(a+h)) 0*max (t-(a+h)) 0)) = 0 ∧
    max (t-a) 0+(-1)*max (t-(a+h)) 0 = 0
  simp [max_eq_right (sub_nonpos.mpr ht),max_eq_right (show t-(a+h) ≤ 0 by linarith)]

theorem burst_tail {a h t : ℝ} (hh : 0 ≤ h) (ht : a+h ≤ t) :
    (burst a h).displacement t = h*(t-a)-h^2/2 ∧ (burst a h).speed t = h := by
  change (1/2:ℝ)*(max (t-a) 0*max (t-a) 0) + (-1)*((1/2:ℝ)*(max (t-(a+h)) 0*max (t-(a+h)) 0)) = _ ∧
    max (t-a) 0+(-1)*max (t-(a+h)) 0 = h
  rw [max_eq_left (show 0 ≤ t-a by linarith),max_eq_left (sub_nonneg.mpr ht)]
  constructor <;> ring

/-- At b, stop the exponential acceleration without changing either
the displacement or the current speed. -/
def stopBrake (a b : ℝ) := add (brake a) (scale (-exp (-2*(b-a))) (brake b))

theorem stopBrake_tail {a b t : ℝ} (ha : a ≤ b) (hb : b ≤ t) :
    (stopBrake a b).displacement t = (stopBrake a b).displacement b +
      (stopBrake a b).speed b*(t-b) ∧ (stopBrake a b).speed t = (stopBrake a b).speed b := by
  have hex : exp (-2*(t-a)) = exp (-2*(b-a))*exp (-2*(t-b)) := by rw [← exp_add]; congr 1; ring
  have hx (c z : ℝ) (h : c ≤ z) : (brake c).displacement z = (1-exp (-2*(z-c)))/2-(z-c) := by
    change (1/2:ℝ)*(1-decay c z)-max (z-c) 0 = _
    rw [decay,max_eq_left (sub_nonneg.mpr h)]; ring
  have hv (c z : ℝ) (h : c ≤ z) : (brake c).speed z = exp (-2*(z-c))-1 := by
    change decay c z-1 = _; rw [decay,max_eq_left (sub_nonneg.mpr h)]
  change (brake a).displacement t + _*(brake b).displacement t = _ ∧
    (brake a).speed t + _*(brake b).speed t = _
  simp only [stopBrake,add,scale,hx a t (ha.trans hb),hx b t hb,hx a b ha,hx b b le_rfl,
    hv a t (ha.trans hb),hv b t hb,hv a b ha,hv b b le_rfl,sub_self,mul_zero,exp_zero,hex]
  constructor <;> ring

/-- Two constant acceleration intervals erase an affine tail with prescribed
initial displacement and speed. The coefficients depend only on the prescribed endpoints. -/
def park (b h x v : ℝ) := add
  (scale (-x/h^2-3*v/(2*h)) (burst b h))
  (scale (x/h^2+v/(2*h)) (burst (b+h) h))

theorem park_tail {b h x v t : ℝ} (hh : 0 < h) (ht : b+2*h ≤ t) :
    x+v*(t-b)+(park b h x v).displacement t = 0 ∧ v+(park b h x v).speed t = 0 := by
  obtain ⟨hx,hv⟩ := burst_tail (a:=b) hh.le (by linarith : b+h ≤ t)
  obtain ⟨hx',hv'⟩ := burst_tail (a:=b+h) hh.le (by linarith : b+h+h ≤ t)
  simp only [park,add,scale,hx,hv,hx',hv']
  constructor <;> field_simp <;> ring

theorem park_before {b h x v t : ℝ} (hh : 0 ≤ h) (ht : t ≤ b) :
    (park b h x v).displacement t=0 ∧ (park b h x v).speed t=0 := by
  obtain ⟨hx,hv⟩ := burst_before hh ht
  obtain ⟨hx',hv'⟩ := burst_before (a:=b+h) hh (by linarith : t ≤ b+h)
  simp [park,add,scale,hx,hv,hx',hv']

def markerCore (lane τ h : ℝ) :=
  let c := 4*lane/(1+h)
  add (scale c (burst (τ-2*h) h)) (scale (2*lane+c*h) (stopBrake (τ-h) (τ+h)))

/-- Compact fixed-clock correction to the nominal passage around one marker. -/
def markerPulse (lane τ h : ℝ) :=
  let p := markerCore lane τ h
  add p (park (τ+h) h (p.displacement (τ+h)) (p.speed (τ+h)))

theorem markerPulse_after {lane τ h t : ℝ} (hh : 0 < h) (ht : τ+3*h ≤ t) :
    (markerPulse lane τ h).displacement t=0 ∧ (markerPulse lane τ h).speed t=0 := by
  let b := τ+h
  let c := 4*lane/(1+h)
  have hbt : b ≤ t := by dsimp [b]; linarith
  have hwt : τ-h ≤ b := by dsimp [b]; linarith
  obtain ⟨hX,hV⟩ := stopBrake_tail hwt hbt
  obtain ⟨h₁,h₂⟩ := burst_tail (a:=τ-2*h) hh.le (by linarith : τ-2*h+h ≤ t)
  obtain ⟨h₃,h₄⟩ := burst_tail (a:=τ-2*h) hh.le (by dsimp [b]; linarith : τ-2*h+h ≤ b)
  let p := markerCore lane τ h
  have hx : p.displacement t = p.displacement b + p.speed b*(t-b) := by
    dsimp only [p,markerCore,add,scale]
    rw [h₁,h₃,h₄,hX]
    ring
  have hv : p.speed t = p.speed b := by
    dsimp only [p,markerCore,add,scale]
    rw [h₂,h₄,hV]
  change p.displacement t+(park b h (p.displacement b) (p.speed b)).displacement t = 0 ∧
    p.speed t+(park b h (p.displacement b) (p.speed b)).speed t = 0
  rw [hx,hv]
  apply park_tail hh
  dsimp [b]; linarith

theorem markerPulse_reference {lane τ h t m : ℝ} (hh : 0 < h) (ht : t ∈ Icc (τ-h) (τ+h))
    (base : PreparedPath) (hx : base.displacement t = m+2*lane*(t-τ))
    (hv : base.speed t = 2*lane) :
    (add base (markerPulse lane τ h)).displacement t +
      (add base (markerPulse lane τ h)).speed t/2 = m+lane := by
  have hm := marker_reference hh ht.1 base hx hv
  obtain ⟨hx',hv'⟩ := brake_before ht.2
  let p := markerCore lane τ h
  obtain ⟨hx'',hv''⟩ := park_before (x:=p.displacement (τ+h)) (v:=p.speed (τ+h)) hh.le ht.2
  change (base.displacement t+(p.displacement t+_))+(base.speed t+(p.speed t+_))/2 = _
  rw [hx'',hv'']
  simpa [p,markerCore,markerEntry,add,scale,stopBrake,hx',hv'] using hm

end PredictiveMemory.CubicExperiment.PreparedPath
