import PredictiveMemory.BPhysicalReturnTest
import PredictiveMemory.BPhysicalGevreyStep

/-! A concrete common return test for both admissible lanes. All geometric
constants are fixed before the root translation, horizon, and physical input. -/
noncomputable section
open Set Real MeasureTheory
namespace PredictiveMemory.BPhysical.RootDetector
open CubicExperiment ReturnGeometry Gevrey

def speedFloor : ℝ := 1/1024
def passTime : ℝ := 1/1000
def rootRadius : ℝ := speedFloor*passTime
def rate : ℝ := max (8/speedFloor) (2/(speedFloor*massFloor)) + 1
def halfWidth : ℝ := min (min rootRadius (speedFloor/rate)) (min (speedFloor*log 2/rate) (speedFloor^2/4))/2
def left (x : ℝ) := x+4*rootRadius-halfWidth
def right (x : ℝ) := x+4*rootRadius+halfWidth
private theorem hc : 0 < speedFloor := by norm_num [speedFloor]
private theorem hτ : 0 < passTime := by norm_num [passTime]
private theorem hr : 0 < rootRadius := mul_pos hc hτ
theorem rate_pos : 0 < rate := by
  unfold rate; linarith [le_max_left (8/speedFloor) (2/(speedFloor*massFloor)),div_pos (by norm_num : (0:ℝ)<8) hc]
theorem halfWidth_pos : 0 < halfWidth := by
  unfold halfWidth; have h := rate_pos; have h' := hc
  exact half_pos (lt_min (lt_min hr (div_pos hc h)) (lt_min (by positivity) (by positivity)))
private theorem widthBounds :
    halfWidth < rootRadius ∧ halfWidth ≤ speedFloor/rate ∧
    halfWidth ≤ speedFloor*log 2/rate ∧ halfWidth ≤ speedFloor^2/4 := by
  let z := min (min rootRadius (speedFloor/rate)) (min (speedFloor*log 2/rate) (speedFloor^2/4))
  have eq : halfWidth = z/2 := rfl
  have zp : 0 < z := by linarith [halfWidth_pos]
  have h := (half_lt_self zp).le
  have h₁ : z ≤ min rootRadius (speedFloor/rate) := min_le_left ..
  have h₂ : z ≤ min (speedFloor*log 2/rate) (speedFloor^2/4) := min_le_right ..
  rw [eq]
  exact ⟨(half_lt_self zp).trans_le (h₁.trans (min_le_left ..)),h.trans (h₁.trans (min_le_right ..)),
    h.trans (h₂.trans (min_le_left ..)),h.trans (h₂.trans (min_le_right ..))⟩

def smoothSafe (p : ℕ) (x : ℝ) :=
  massFloor/2 + (x-massFloor/2)*step p ((x-massFloor/2)/(massFloor/2))

def build (p : ℕ) (x : ℝ) : Detector (left x) (right x) speedFloor where
  rate := rate
  rate_pos := rate_pos
  buffer := halfWidth
  fast := by
    have h : 8/speedFloor ≤ rate := by unfold rate; linarith [le_max_left (8/speedFloor) (2/(speedFloor*massFloor))]
    have h' := (div_le_iff₀ hc).mp h
    apply (div_le_iff₀ rate_pos).mpr; nlinarith
  clear := widthBounds.2.1
  quick := by
    have h := (le_div_iff₀ rate_pos).mp widthBounds.2.2.1
    rw [mul_div_assoc',div_le_iff₀ (mul_pos (by norm_num) hc)]
    dsimp only [left,right]; linarith
  accuracy := by
    have h : 2/(speedFloor*massFloor) ≤ rate := by
      unfold rate; linarith [le_max_right (8/speedFloor) (2/(speedFloor*massFloor))]
    exact (div_le_iff₀ rate_pos).mpr (by linarith [(div_le_iff₀ (mul_pos hc massFloor_pos)).mp h])
  χ z := step p ((left x-z)/halfWidth)
  χcont := (step_smooth p).continuous.comp (by fun_prop)
  χbox z := step_box .. 
  inactive z hz := step_zero p (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz.1) halfWidth_pos.le)
  away z hz := step_one p ((le_div_iff₀ halfWidth_pos).mpr (by linarith))
  safe := smoothSafe p
  safe_cont := by have h := (step_smooth p).continuous; unfold smoothSafe; fun_prop
  safe_pos t := by
    unfold smoothSafe
    by_cases h : t ≤ massFloor/2
    · rw [step_zero p (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (half_pos massFloor_pos).le),mul_zero,add_zero]
      exact half_pos massFloor_pos
    · exact add_pos_of_pos_of_nonneg (half_pos massFloor_pos) (mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (step_box _ _).1)
  safe_eq t ht := by
    unfold smoothSafe
    rw [step_one p ((le_div_iff₀ (half_pos massFloor_pos)).mpr (by linarith)),mul_one]; ring
  step z := step p ((z-6*speedFloor)/(2*speedFloor))
  step_cont := (step_smooth p).continuous.comp (by fun_prop)
  step_box z := step_box ..
  step_zero z hz := step_zero p (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) (by norm_num [speedFloor]))
  step_one z hz := step_one p ((le_div_iff₀ (by norm_num [speedFloor] : 0 < 2*speedFloor)).mpr (by linarith))

def density (p : ℕ) (x z : ℝ) := (bump p ((z-left x)/(2*halfWidth))/bumpMass p)/(2*halfWidth)
def velocityGate (p : ℕ) (v : ℝ) := step p ((v-2*speedFloor)/(2*speedFloor))
def capacity (T : ℝ) := ⌊T/(speedFloor/4)⌋₊+1
def test (p : ℕ) (x T : ℝ) (u : Input 1) (a b : ℝ) :=
  returnTest (capacity T) ((build p x).moment u (density p x) (velocityGate p) a b)

private theorem density_support (p : ℕ) (x z : ℝ) (hz : z ∉ Ioo (left x) (right x)) : density p x z = 0 := by
  unfold density
  rw [bump_zero p ?_]; simp
  intro h
  have hp : 0 < 2*halfWidth := mul_pos (by norm_num) halfWidth_pos
  have h₁ := (div_pos_iff_of_pos_right hp).mp h.1
  have h₂ := (div_lt_iff₀ hp).mp h.2
  apply hz
  constructor <;> dsimp only [left,right] at * <;> linarith

private theorem density_mass (p : ℕ) (x : ℝ) : (∫ z in left x..right x, density p x z) = 1 := by
  let f := fun z => step p ((z-left x)/(2*halfWidth))
  have hp : 0 < 2*halfWidth := mul_pos (by norm_num) halfWidth_pos
  have hd (z : ℝ) : HasDerivAt f (density p x z) z := by
    have h := (step_hasDerivAt p ((z-left x)/(2*halfWidth))).comp z
      (((hasDerivAt_id z).sub_const _).div_const (2*halfWidth))
    convert h using 1; dsimp [density]; ring
  have hcc := (bump_smooth p).continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
    ((by unfold density; fun_prop : Continuous (density p x)).intervalIntegrable ..)]
  dsimp only [f]
  rw [step_one p ((le_div_iff₀ hp).mpr (by dsimp [left,right]; ring_nf; rfl)),
    step_zero p (by rw [sub_self,zero_div]),sub_zero]

/-- For one test fixed at a root and a horizon, the exact two assertions on
localized spans in the manuscript, including both velocity lanes. -/
theorem localized (p : ℕ) (x T : ℝ) (u : Input 1) {a b lane : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hT : b-a ≤ T) (hlane : lane ∈ ({4/100,5/100} : Set ℝ))
    (hv : |velocity u a-lane| ≤ 1/200)
    (hs : |position u a-x| ≤ rootRadius) (he : |position u b-x| ≤ rootRadius) :
    (b-a < passTime → test p x T u a b = 1) ∧ (passTime ≤ b-a → test p x T u a b = 0) := by
  have h₉ : 9*speedFloor + 2*passTime ≤ velocity u a := by
    have low := (abs_le.mp hv).1
    simp only [mem_insert_iff,mem_singleton_iff] at hlane
    rcases hlane with rfl|rfl <;> norm_num [speedFloor,passTime] at * <;> linarith
  have pass := first_pass u ha halfWidth_pos widthBounds.1 hτ (mul_pos (by norm_num : (0:ℝ)<9) hc)
    (show 6*rootRadius ≤ 2*(9*speedFloor)*passTime by norm_num [rootRadius,speedFloor,passTime]) h₉ hs he
  refine ⟨fun h => (build p x).short_test _ hab (pass.1 h) (density_support p x),?_⟩
  intro hl
  obtain ⟨E,_⟩ := pass.2 hl
  let C : Crossing u a b (left x) (right x) speedFloor :=
    ⟨E.entry,E.exitTime,E.first,E.last,E.ordered,E.left,E.right,fun t ht => by linarith [E.forward t ht,hc]⟩
  have hleft (q : ℝ) (hh : |position u q-x| ≤ rootRadius) : position u q ≤ left x := by
    unfold left; linarith [(abs_le.mp hh).2,widthBounds.1,hr]
  have hscale : 0 < speedFloor/4 := by norm_num [speedFloor]
  have hcont : Continuous (density p x) := by have h := (bump_smooth p).continuous; unfold density; fun_prop
  apply (build p x).long_test ha hab hc (hleft _ hs) (hleft _ he) hscale (by norm_num [speedFloor])
    (show right x-left x ≤ 2*speedFloor*(speedFloor/4) by dsimp [right,left]; linarith [widthBounds.2.2.2])
    (Nat.add_le_add_right (Nat.floor_mono (div_le_div_of_nonneg_right hT hscale.le)) 1)
    C (E.forward _ (left_mem_Icc.mpr E.ordered.le)) hcont (density_support p x) (density_mass p x)
  · exact fun v hh => step_zero p (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) (by norm_num [speedFloor]))
  · exact fun v hh => step_one p ((le_div_iff₀ (by norm_num [speedFloor] : 0 < 2*speedFloor)).mpr (by linarith))

end PredictiveMemory.BPhysical.RootDetector
