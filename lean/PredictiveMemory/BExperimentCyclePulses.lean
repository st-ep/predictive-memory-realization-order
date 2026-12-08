import PredictiveMemory.BExperimentCycle

/-! Fixed-clock pulses for the prepared position. Three translated rectangular
accelerations with coefficients 1, -2, 1 have zero impulse and zero first
moment. Their exact cancellation keeps all later event times fixed. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped NNReal Topology
namespace PredictiveMemory.CubicExperiment.PreparedPath

def add (p q : PreparedPath) : PreparedPath where
  displacement t := p.displacement t + q.displacement t
  speed t := p.speed t + q.speed t
  acceleration t := p.acceleration t + q.acceleration t
  measurable_acceleration := p.measurable_acceleration.add q.measurable_acceleration
  displacement_ac a b := (p.displacement_ac a b).fun_add (q.displacement_ac a b)
  speed_ac a b := (p.speed_ac a b).fun_add (q.speed_ac a b)
  displacement_deriv := by
    filter_upwards [p.displacement_deriv,q.displacement_deriv] with t hp hq using hp.add hq
  speed_deriv := by
    filter_upwards [p.speed_deriv,q.speed_deriv] with t hp hq using hp.add hq

def scale (c : ℝ) (p : PreparedPath) : PreparedPath where
  displacement t := c*p.displacement t
  speed t := c*p.speed t
  acceleration t := c*p.acceleration t
  measurable_acceleration := measurable_const.mul p.measurable_acceleration
  displacement_ac a b := (p.displacement_ac a b).const_mul c
  speed_ac a b := (p.speed_ac a b).const_mul c
  displacement_deriv := p.displacement_deriv.mono fun _ h => h.const_mul c
  speed_deriv := p.speed_deriv.mono fun _ h => h.const_mul c

@[simp] theorem drive_add (p q : PreparedPath) (t : ℝ) :
    (add p q).drive t = p.drive t + q.drive t := by simp [drive,add]; ring

@[simp] theorem drive_scale (c : ℝ) (p : PreparedPath) (t : ℝ) :
    (scale c p).drive t = c*p.drive t := by simp [drive,scale]; ring

private def ramp (a t : ℝ) : ℝ := max (t-a) 0
private def step (a t : ℝ) : ℝ := if a < t then 1 else 0

private theorem ramp_ac (a b c : ℝ) : AbsolutelyContinuousOnInterval (ramp a) b c := by
  have h : LipschitzWith 1 (fun t : ℝ => t-a) :=
    lipschitzWith_iff_dist_le_mul.mpr fun _ _ => by simp
  exact (h.max_const 0).lipschitzOnWith.absolutelyContinuousOnInterval

private theorem ramp_deriv (a : ℝ) : ∀ᵐ t, HasDerivAt (ramp a) (step a t) t := by
  filter_upwards [volume.ae_ne a] with t ht
  rcases lt_or_gt_of_ne ht with h | h
  · rw [step,if_neg h.not_gt]
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with s hs
    simp [ramp,max_eq_right (sub_nonpos.mpr hs.le)]
  · rw [step,if_pos h]
    apply ((hasDerivAt_id t).sub_const a).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with s hs
    simp [ramp,max_eq_left (sub_nonneg.mpr hs.le)]

/-- Unit acceleration switched on at time a. -/
def hinge (a : ℝ) : PreparedPath where
  displacement t := (1/2:ℝ)*(ramp a t*ramp a t)
  speed := ramp a
  acceleration := step a
  measurable_acceleration := measurable_const.ite measurableSet_Ioi measurable_const
  displacement_ac b c := ((ramp_ac a b c).fun_mul (ramp_ac a b c)).const_mul (1/2)
  speed_ac := ramp_ac a
  speed_deriv := ramp_deriv a
  displacement_deriv := by
    filter_upwards [ramp_deriv a,volume.ae_ne a] with t hd ht
    convert (hd.mul hd).const_mul (1/2:ℝ) using 1
    rcases lt_or_gt_of_ne ht with h | h
    · simp [step,ramp,if_neg h.not_gt,max_eq_right (sub_nonpos.mpr h.le)]
    · simp [step,if_pos h]; ring

/-- Unit acceleration supported between a and a+h. -/
def burst (a h : ℝ) := add (hinge a) (scale (-1) (hinge (a+h)))

/-- Two compensations after one payload burst reset both position and speed. -/
def leafPulse (a h d : ℝ) :=
  add (burst a h) (add (scale (-2) (burst (a+d) h)) (burst (a+2*d) h))

theorem leafPulse_before {a h d t : ℝ} (hh : 0 ≤ h) (hd : 0 ≤ d) (ht : t ≤ a) :
    (leafPulse a h d).displacement t = 0 ∧
      (leafPulse a h d).speed t = 0 ∧ (leafPulse a h d).acceleration t = 0 := by
  simp [leafPulse,burst,add,scale,hinge,ramp,step,
    max_eq_right (show t-a ≤ 0 by linarith), max_eq_right (show t-(a+h) ≤ 0 by linarith),
    max_eq_right (show t-(a+d) ≤ 0 by linarith), max_eq_right (show t-(a+d+h) ≤ 0 by linarith),
    max_eq_right (show t-(a+2*d) ≤ 0 by linarith),max_eq_right (show t-(a+2*d+h) ≤ 0 by linarith),
    if_neg (show ¬a < t by linarith), if_neg (show ¬a+h < t by linarith),
    if_neg (show ¬a+d < t by linarith), if_neg (show ¬a+d+h < t by linarith),
    if_neg (show ¬a+2*d < t by linarith), if_neg (show ¬a+2*d+h < t by linarith)]

theorem leafPulse_after {a h d t : ℝ} (hh : 0 ≤ h) (hd : 0 ≤ d) (ht : a+2*d+h ≤ t) :
    (leafPulse a h d).displacement t = 0 ∧ (leafPulse a h d).speed t = 0 := by
  simp only [leafPulse,burst,add,scale,hinge,ramp,
    max_eq_left (show 0 ≤ t-a by linarith),max_eq_left (show 0 ≤ t-(a+h) by linarith),
    max_eq_left (show 0 ≤ t-(a+d) by linarith),max_eq_left (show 0 ≤ t-(a+d+h) by linarith),
    max_eq_left (show 0 ≤ t-(a+2*d) by linarith),max_eq_left (show 0 ≤ t-(a+2*d+h) by linarith)]
  constructor <;> ring

theorem leafPulse_payload {a h d t : ℝ} (hh : 0 < h) (hd : h ≤ d)
    (ht : t ∈ Ioc a (a+h)) : (leafPulse a h d).acceleration t = 1 := by
  rcases ht with ⟨h₁,h₂⟩
  simp [leafPulse,burst,add,scale,hinge,step,h₁,
    if_neg h₂.not_gt,if_neg (show ¬a+d < t by linarith),if_neg (show ¬a+d+h < t by linarith),
    if_neg (show ¬a+2*d < t by linarith),if_neg (show ¬a+2*d+h < t by linarith)]


/-- The nominal acceleration program of Appendix I, prior to scaling by
the chosen velocity lane. Each burst occupies exactly its stated duration. -/
def nominalUnit : PreparedPath :=
  add (scale (-1) (burst 0 (1/3))) (add (burst (2/3) (2/3))
    (add (scale (-1) (burst (7/3) (2/3))) (burst (10/3) (1/3))))

def nominal (lane : ℝ) : PreparedPath := scale (6*lane) nominalUnit

private theorem ramp_zero {a t : ℝ} (h : t ≤ a) : ramp a t = 0 :=
  max_eq_right (sub_nonpos.mpr h)

private theorem ramp_linear {a t : ℝ} (h : a ≤ t) : ramp a t = t-a :=
  max_eq_left (sub_nonneg.mpr h)

private theorem step_zero {a t : ℝ} (h : t ≤ a) : step a t = 0 := if_neg h.not_gt
private theorem step_one {a t : ℝ} (h : a < t) : step a t = 1 := if_pos h

local macro "resolve_ramp " c:term " at_time " t:ident : tactic =>
  `(tactic|
    first
    | have h : $t ≤ ($c : ℝ) := by linarith
      simp only [ramp_zero h, step_zero h]
    | have h : ($c : ℝ) < $t := by linarith
      simp only [ramp_linear h.le, step_one h]
    | have h : ($c : ℝ) ≤ $t := by linarith
      simp only [ramp_linear h])

local macro "nominal_switches " t:ident : tactic =>
  `(tactic|
    (resolve_ramp (0:ℝ) at_time $t
     resolve_ramp (0+1/3:ℝ) at_time $t
     resolve_ramp (2/3:ℝ) at_time $t
     resolve_ramp (2/3+2/3:ℝ) at_time $t
     resolve_ramp (7/3:ℝ) at_time $t
     resolve_ramp (7/3+2/3:ℝ) at_time $t
     resolve_ramp (10/3:ℝ) at_time $t
     resolve_ramp (10/3+1/3:ℝ) at_time $t))

/-- The central passage has constant physical velocity and crosses zero
halfway through its unit-duration interval. -/
theorem nominal_pass {t : ℝ} (ht : t ∈ Icc (4/3:ℝ) (7/3)) (lane : ℝ) :
    (nominal lane).displacement t = 2*lane*(t-11/6) ∧ (nominal lane).speed t = 2*lane := by
  obtain ⟨ha,hb⟩ := ht
  simp only [nominal,nominalUnit,scale,add,burst,hinge]
  nominal_switches t
  constructor <;> ring

theorem nominal_rest {t : ℝ} (ht : 11/3 ≤ t) (lane : ℝ) :
    (nominal lane).displacement t = 0 ∧ (nominal lane).speed t = 0 := by
  simp only [nominal,nominalUnit,scale,add,burst,hinge]
  nominal_switches t
  constructor <;> ring

theorem nominal_before {t : ℝ} (ht : t ≤ 0) (lane : ℝ) :
    (nominal lane).displacement t = 0 ∧ (nominal lane).speed t = 0 := by
  simp only [nominal,nominalUnit,scale,add,burst,hinge]
  nominal_switches t
  constructor <;> ring

set_option maxHeartbeats 1000000 in
/-- Global position, speed and acceleration envelopes for the nominal cycle.
These bounds hold before startup, during the whole return and after parking. -/
theorem nominalUnit_bounds (t : ℝ) :
    |nominalUnit.displacement t| ≤ 2/9 ∧ |nominalUnit.speed t| ≤ 1/3 ∧
      |nominalUnit.acceleration t| ≤ 1 := by
  by_cases h₀ : t ≤ 0
  swap
  by_cases h₁ : t ≤ 1/3
  swap
  by_cases h₂ : t ≤ 2/3
  swap
  by_cases h₃ : t ≤ 4/3
  swap
  by_cases h₄ : t ≤ 7/3
  swap
  by_cases h₅ : t ≤ 3
  swap
  by_cases h₆ : t ≤ 10/3
  swap
  by_cases h₇ : t ≤ 11/3
  all_goals
    simp only [nominalUnit,scale,add,burst,hinge,abs_le]
    nominal_switches t
    have hb (a b : ℝ) (h : a ≤ t) (h' : t ≤ b) := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')
    try have hp := hb (0:ℝ) (1/3) (by linarith) (by linarith)
    try have hp := hb (2/3:ℝ) (4/3) (by linarith) (by linarith)
    try have hp := hb (7/3:ℝ) 3 (by linarith) (by linarith)
    try have hp := hb (10/3:ℝ) (11/3) (by linarith) (by linarith)
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith [sq_nonneg (t-1),sq_nonneg (t-8/3)]

/-- Every nominal write or read cycle is an admissible physical program,
with a uniform margin for the local tree patches. -/
theorem nominal_drive {lane : ℝ} (h₀ : 0 ≤ lane) (h₁ : lane ≤ 1/20) (t : ℝ) :
    |(nominal lane).drive t| ≤ 11/15 := by
  obtain ⟨hx,hv,ha⟩ := nominalUnit_bounds t
  have hu : |nominalUnit.drive t| ≤ 22/9 := by
    unfold drive
    calc
      _ ≤ |nominalUnit.acceleration t|+|3*nominalUnit.speed t|+|2*nominalUnit.displacement t| :=
        (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
      _ ≤ 22/9 := by rw [abs_mul,abs_mul]; norm_num; linarith
  rw [nominal,drive_scale,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 6*lane)]
  calc
    _ ≤ (6*(1/20:ℝ))*(22/9:ℝ) := mul_le_mul (by linarith) hu (abs_nonneg _) (by norm_num)
    _ = _ := by norm_num


set_option maxHeartbeats 1000000 in
/-- In the central spatial interval, each non-nominal passage has
nonpositive velocity. Thus a positive-lane gate selects the intended pass. -/
theorem nominal_positive_pass {t lane : ℝ} (hl : 0 < lane)
    (hx : |(nominal lane).displacement t| < lane) (hv : 0 < (nominal lane).speed t) :
    t ∈ Icc (4/3:ℝ) (7/3) := by
  change |6*lane*nominalUnit.displacement t| < lane at hx
  change 0 < 6*lane*nominalUnit.speed t at hv
  have hs : 0 < nominalUnit.speed t := pos_of_mul_pos_right hv (by positivity)
  have hs' : -1/6 < nominalUnit.displacement t ∧ nominalUnit.displacement t < 1/6 := by
    rw [abs_lt] at hx
    constructor
    · apply lt_of_not_ge
      intro h; nlinarith [mul_le_mul_of_nonneg_left h hl.le,hx.1]
    · apply lt_of_not_ge
      intro h; nlinarith [mul_le_mul_of_nonneg_left h hl.le,hx.2]
  clear hx hv
  by_cases h₀ : t ≤ 0
  swap
  by_cases h₁ : t ≤ 1/3
  swap
  by_cases h₂ : t ≤ 2/3
  swap
  by_cases h₃ : t ≤ 4/3
  swap
  by_cases h₄ : t ≤ 7/3
  · exact ⟨by linarith,h₄⟩
  by_cases h₅ : t ≤ 3
  swap
  by_cases h₆ : t ≤ 10/3
  swap
  by_cases h₇ : t ≤ 11/3
  all_goals
    exfalso
    revert hs' hs
    simp only [nominalUnit,scale,add,burst,hinge]
    nominal_switches t
    rintro hv ⟨hx₁,hx₂⟩
    try have hquad := mul_nonneg (show 0 ≤ t-2/3 by linarith) (show 0 ≤ 4/3-t by linarith)
    try have hquad := mul_nonneg (show 0 ≤ t-7/3 by linarith) (show 0 ≤ 3-t by linarith)
    nlinarith

end PredictiveMemory.CubicExperiment.PreparedPath
