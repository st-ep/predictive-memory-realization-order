import PredictiveMemory.BPhysicalAddress
import PredictiveMemory.CubicWindow

/-! The common physical address for the lower experiment under an arbitrary
measurable input. Its position is continuously differentiable even at control
switches, because the direct input terms cancel. -/
noncomputable section
open MeasureTheory Set Real Filter
open scoped NNReal
namespace PredictiveMemory.CubicExperiment
open Bilinear

def firstAddress (u : Input 1) : ℝ → ℝ :=
  response 1 0 (fun t => signal u t / 2)
def secondAddress (u : Input 1) : ℝ → ℝ := response 2 0 (signal u)
def velocity (u : Input 1) (t : ℝ) : ℝ := secondAddress u t - firstAddress u t
def position (u : Input 1) (t : ℝ) : ℝ := 2 * firstAddress u t - secondAddress u t

private theorem response_continuous (l : ℝ) {f : ℝ → ℝ}
    (hf : ∀ a b, IntervalIntegrable f volume a b) : Continuous (response l 0 f) := by
  unfold response
  exact (by fun_prop : Continuous (fun t : ℝ => exp (-l*t))).mul
    (continuous_const.add (intervalIntegral.continuous_primitive
      (fun a b => (hf a b).continuousOn_mul (g := fun t => exp (l*t)) (by fun_prop)) 0))

theorem velocity_continuous (u : Input 1) : Continuous (velocity u) :=
  (response_continuous 2 (signal_int u)).sub
    (response_continuous 1 (fun a b => (signal_int u a b).div_const 2))

theorem address_bounds (u : Input 1) {t : ℝ} (ht : 0 ≤ t) :
    |firstAddress u t| ≤ 1/2 ∧ |secondAddress u t| ≤ 1/2 := by
  constructor
  · apply response_bound ht (by norm_num) ((signal_int u 0 t).div_const 2)
    intro b _
    rw [abs_div]; norm_num; linarith [signal_bound u b]
  · apply response_bound ht (by norm_num) (signal_int u 0 t)
    intro b _; linarith [signal_bound u b]

/-- The two filters in the experiment are exactly the first two coordinates
of every physical summand when they are driven by the same measurable input. -/
theorem cascade_address (C : BPhysical.Cascade) (u : Input 1) (t : ℝ≥0) :
    C.trajectory u t 0 = firstAddress u t ∧ C.trajectory u t 1 = secondAddress u t := by
  have h := C.addresses_eq u t.2
  exact ⟨congrFun h 0,congrFun h 1⟩

private theorem first_eq (u : Input 1) (t : ℝ) :
    firstAddress u t = ∫ b in (0:ℝ)..t, -firstAddress u b + signal u b/2 := by
  simpa [firstAddress] using response_integral 1 0 ((signal_int u 0 t).div_const 2)
private theorem second_eq (u : Input 1) (t : ℝ) :
    secondAddress u t = ∫ b in (0:ℝ)..t, -2 * secondAddress u b + signal u b := by
  simpa [secondAddress] using response_integral 2 0 (signal_int u 0 t)

private theorem integrable_first (u : Input 1) (a b : ℝ) :
    IntervalIntegrable (fun t => -firstAddress u t + signal u t/2) volume a b :=
  ((response_continuous 1 (fun c d => (signal_int u c d).div_const 2)).neg.intervalIntegrable ..).add
    ((signal_int u a b).div_const 2)
private theorem integrable_second (u : Input 1) (a b : ℝ) :
    IntervalIntegrable (fun t => -2 * secondAddress u t + signal u t) volume a b :=
  (((response_continuous 2 (signal_int u)).intervalIntegrable ..).const_mul (-2)).add (signal_int u a b)

theorem position_hasDerivAt (u : Input 1) (t : ℝ) : HasDerivAt (position u) (2*velocity u t) t := by
  have eqn : position u = fun r => ∫ q in (0:ℝ)..r, 2*velocity u q := by
    funext r
    rw [position, first_eq u r, second_eq u r, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((integrable_first u 0 r).const_mul 2) (integrable_second u 0 r)]
    apply intervalIntegral.integral_congr
    intro q _; dsimp [velocity]; ring
  have hcont : Continuous (fun s => 2*velocity u s) := continuous_const.mul (velocity_continuous u)
  rw [eqn]
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable ..)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt

private theorem velocity_increment (u : Input 1) (a b : ℝ) :
    velocity u b - velocity u a =
      ∫ t in a..b, (-2 * secondAddress u t + signal u t) - (-firstAddress u t + signal u t/2) := by
  let f := fun t => -2*secondAddress u t + signal u t
  let g := fun t => -firstAddress u t + signal u t/2
  have he (t) : velocity u t = ∫ q in (0:ℝ)..t, f q - g q := by
    rw [velocity, first_eq u t, second_eq u t, intervalIntegral.integral_sub (integrable_second u 0 t) (integrable_first u 0 t)]
  have h (a b) : IntervalIntegrable (fun q => f q-g q) volume a b :=
    (integrable_second u a b).sub (integrable_first u a b)
  rw [he, he, ← intervalIntegral.integral_add_adjacent_intervals (h 0 a) (h a b)]
  ring

theorem velocity_lipschitz (u : Input 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |velocity u b-velocity u a| ≤ 2*|b-a| := by
  wlog hab : a ≤ b generalizing a b
  · simpa only [abs_sub_comm (velocity u b), abs_sub_comm b] using
      (this hb ha (le_of_not_ge hab))
  rw [velocity_increment, abs_of_nonneg (sub_nonneg.mpr hab)]
  apply (intervalIntegral.abs_integral_le_integral_abs hab).trans
  have hbound (s) (hs : s ∈ Icc a b) :
      |(-2 * secondAddress u s + signal u s) - (-firstAddress u s + signal u s/2)| ≤ 2 := by
    obtain ⟨h₁,h₂⟩ := address_bounds u (ha.trans hs.1)
    have hu := signal_bound u s
    rw [abs_le] at h₁ h₂ hu ⊢
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,hu.1,hu.2]
  exact (intervalIntegral.integral_mono_on (μ := volume) hab
    ((integrable_second u a b).sub (integrable_first u a b)).abs
    (g := fun _ => 2) intervalIntegrable_const hbound).trans (by simp [mul_comm])

/-- The abstract width estimate applies on actual arbitrary-input physical
passes with a free spatial translation, including repeated visits and holds. -/
theorem address_gated_bell (u : Input 1) (B V : ℝ → ℝ) (hB : Continuous B) (hI : Integrable B)
    (hB0 : ∀ z, 0 ≤ B z) (hB1 : ∀ z, B z ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (center lane : ℝ) {w c band tail : ℝ}
    (hw : 0 < w) (hc : 0 < c) (htail : 0 ≤ tail)
    (hwindow : c ≤ 2*(lane-band-2*(b-a)))
    (hV : Continuous V) (hV1 : ∀ z, V z ≤ 1) (hoff : ∀ z, band < |z-lane| → V z ≤ tail) :
    (∫ t in a..b, B ((position u t-center)/w) * V (velocity u t)) ≤
      (w/c)*(∫ z, B z) + (b-a)*tail :=
  gated_bell_on_window B (position u) (velocity u) V hB hI hB0 hB1 hab center lane hw hc
    (by norm_num : (0:ℝ) ≤ 2) htail (fun t _ => position_hasDerivAt u t)
    (velocity_continuous u).continuousOn (fun _ ht _ hq => velocity_lipschitz u (ha.trans hq.1) (ha.trans ht.1))
    hwindow hV hV1 hoff

end PredictiveMemory.CubicExperiment
