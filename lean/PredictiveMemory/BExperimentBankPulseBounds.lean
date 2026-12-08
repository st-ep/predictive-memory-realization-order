import PredictiveMemory.BExperimentBankCalendar
import PredictiveMemory.BExperimentBankSites

/-! Clock coordinates and uniform bounds on the size of each local
perturbation. These control event placement in the physical position chart. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace PredictiveMemory.CubicExperiment.Calendar
open PreparedPath

def chart (lane t : ℝ) := 2*lane*(t-11/6)

theorem chart_difference {lane : ℝ} (hl : 0 < lane) (m t : ℝ) :
    chart lane t-m = 2*lane*(t-crossing lane m) := by
  unfold chart crossing
  field_simp; ring

theorem marker_clock {lane T w m t : ℝ} (hl : 0 < lane) :
    t ∈ Icc (crossing lane m-2*(T*w/lane)) (crossing lane m+3*(T*w/lane)) ↔
      chart lane t ∈ Icc (m-4*T*w) (m+6*T*w) := by
  have hd := chart_difference hl m t
  have he : lane*(T*w/lane) = T*w := by field_simp
  constructor
  · rintro ⟨a,b⟩
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left a hl.le,mul_le_mul_of_nonneg_left b hl.le]
  · rintro ⟨a,b⟩
    constructor
    · by_contra! h
      nlinarith [mul_lt_mul_of_pos_left h hl]
    · by_contra! h
      nlinarith [mul_lt_mul_of_pos_left h hl]

theorem marker_plateau {lane T w m t : ℝ} (hl : 0 < lane)
    (hx : |chart lane t-m| ≤ 2*T*w) :
    t ∈ Icc (crossing lane m-T*w/lane) (crossing lane m+T*w/lane) := by
  rw [chart_difference hl] at hx
  have he : lane*(T*w/lane)=T*w := by field_simp
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  constructor <;> by_contra! h <;> nlinarith [mul_lt_mul_of_pos_left h hl]

/-- Local marker displacement is quadratic in the plateau time. The
bounds remain valid at all clock times, including the parking slots. -/
theorem marker_shift_envelope {lane : ℝ} (hl : 0 < lane) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ τ t : ℝ,
      |(markerPulse lane τ h).displacement t| ≤ (9/2)*lane*(5*h)^2 ∧
      |(markerPulse lane τ h).speed t| ≤ (9/2)*lane*(5*h) := by
  filter_upwards [marker_acceleration_bound hl,self_mem_nhdsWithin] with h hA hh τ t
  have h₀ : 0 < h := hh
  by_cases hw : t ∈ Icc (τ-2*h) (τ+3*h)
  · obtain ⟨hx,hv⟩ := markerPulse_before (lane:=lane) (τ:=τ) h₀ le_rfl
    simpa only [show τ+3*h-(τ-2*h)=5*h by ring] using state_on_window _ hw hx hv (fun q _ => hA τ q)
  · obtain ⟨hx,hv,_⟩ := markerPulse_off (lane:=lane) h₀ hw
    rw [hx,hv,abs_zero]
    constructor <;> positivity

theorem marker_displacement_small {lane T w : ℝ} (hl : 0 < lane) (hw : 0 < w)
    (hsmall : 900*T^2*w ≤ lane) {d : ℝ}
    (hd : |d| ≤ (9/2)*lane*(5*(T*w/lane))^2) : |d| ≤ w/8 := by
  apply hd.trans
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hsmall hw.le]

/-- The full compensated leaf, including both reversals, stays inside its
quadratic displacement budget. -/
theorem leaf_shift_envelope {a h d V t : ℝ} (hh : 0 ≤ h) (hd : 0 ≤ d) (hV : |V| ≤ 1/10) :
    |(scale V (leafPulse a h d)).displacement t| ≤ (1/5)*(2*d+h)^2 ∧
    |(scale V (leafPulse a h d)).speed t| ≤ (1/5)*(2*d+h) := by
  by_cases ht : t ∈ Icc a (a+2*d+h)
  · obtain ⟨hx,hv,_⟩ := leafPulse_before (a:=a) hh hd le_rfl
    have hbound := state_on_window (scale V (leafPulse a h d)) ht (by simp [scale,hx]) (by simp [scale,hv])
      (A:=1/5) (fun q _ => by
        change |V*(leafPulse a h d).acceleration q| ≤ _
        rw [abs_mul]
        have e := mul_le_mul hV (leafPulse_acceleration (a:=a) (d:=d) (t:=q) hh) (abs_nonneg _) (by norm_num)
        linarith)
    simpa only [show a+2*d+h-a=2*d+h by ring] using hbound
  · obtain ⟨hx,hv,_⟩ := leafPulse_off hh hd ht
    simp only [scale,hx,hv,mul_zero,abs_zero]
    constructor <;> positivity

end PredictiveMemory.CubicExperiment.Calendar
