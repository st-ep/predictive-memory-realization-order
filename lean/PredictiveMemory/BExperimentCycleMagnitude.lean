import PredictiveMemory.BExperimentCycleMarkers
import PredictiveMemory.BExperimentCycleMarks

/-! Amplitude control for prepared corrections. All estimates here use the
physical drive, including its velocity and displacement terms. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped NNReal Topology
namespace PredictiveMemory.CubicExperiment.PreparedPath

/-- A bounded acceleration acting on a compact interval from rest. -/
theorem state_on_window (p : PreparedPath) {a b t A : ℝ} (ht : t ∈ Icc a b)
    (h₀ : p.displacement a=0) (hv₀ : p.speed a=0)
    (hA : ∀ s ∈ Icc a b, |p.acceleration s| ≤ A) :
    |p.displacement t| ≤ A*(b-a)^2 ∧ |p.speed t| ≤ A*(b-a) := by
  have hab := ht.1.trans ht.2
  have hA₀ := (abs_nonneg _).trans (hA _ ⟨le_rfl,hab⟩)
  have hv (s : ℝ) (hs : s ∈ Icc a b) : |p.speed s| ≤ A*(b-a) := by
    have h := p.integral_acceleration a s
    rw [hv₀,sub_zero] at h
    rw [← h,← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=A) _).trans
    · rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
      exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) hA₀
    · intro q hq
      rw [uIoc_of_le hs.1] at hq
      simpa [Real.norm_eq_abs] using hA q ⟨hq.1.le,hq.2.trans hs.2⟩
  have hx : |p.displacement t| ≤ A*(b-a)^2 := by
    rw [← sub_zero (p.displacement t),← h₀,← p.integral_speed,← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=A*(b-a)) _).trans
    · rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact (mul_le_mul_of_nonneg_left (show t-a ≤ b-a by linarith [ht.2])
        (mul_nonneg hA₀ (sub_nonneg.mpr hab))).trans_eq (by ring)
    · intro q hq
      rw [uIoc_of_le ht.1] at hq
      simpa [Real.norm_eq_abs] using hv q ⟨hq.1.le,hq.2.trans ht.2⟩
  exact ⟨hx,hv t ht⟩

/-- A bounded acceleration acting on a compact interval from rest. -/
theorem drive_on_window (p : PreparedPath) {a b t A : ℝ} (ht : t ∈ Icc a b)
    (h₀ : p.displacement a=0) (hv₀ : p.speed a=0)
    (hA : ∀ s ∈ Icc a b, |p.acceleration s| ≤ A) :
    |p.drive t| ≤ A*(1+3*(b-a)+2*(b-a)^2) := by
  obtain ⟨hx,hv⟩ := state_on_window p ht h₀ hv₀ hA
  calc
    _ ≤ |p.acceleration t|+|3*p.speed t|+|2*p.displacement t| :=
      (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
    _ ≤ _ := by rw [abs_mul,abs_mul]; norm_num; nlinarith [hA t ht,hv,hx]

theorem burst_acceleration {a h t : ℝ} (hh : 0 ≤ h) :
    (burst a h).acceleration t = if t ∈ Ioc a (a+h) then 1 else 0 := by
  change (if a < t then 1 else 0)+(-1)*(if a+h < t then 1 else 0) = _
  simp only [Set.mem_Ioc]
  by_cases h₁ : a < t
  · by_cases h₂ : a+h < t
    · simp [h₁,h₂,h₂.not_ge]
    · simp [h₁,h₂,le_of_not_gt h₂]
  · have h₂ : ¬ a+h < t := by linarith
    simp [h₁,h₂]

theorem leafPulse_acceleration {a h d t : ℝ} (hh : 0 ≤ h) :
    |(leafPulse a h d).acceleration t| ≤ 2 := by
  change |(burst a h).acceleration t + ((-2)*(burst (a+d) h).acceleration t + (burst (a+2*d) h).acceleration t)| ≤ 2
  rw [burst_acceleration hh,burst_acceleration hh,burst_acceleration hh]
  split_ifs <;> norm_num

/-- On the full support the signed data correction costs a bounded drive,
uniformly in its entry V. Both compensation intervals are included. -/
theorem leafPulse_drive_bound {a h d t V : ℝ} (hh : 0 ≤ h) (hd : 0 ≤ d)
    (ht : t ∈ Icc a (a+2*d+h)) :
    |(scale V (leafPulse a h d)).drive t| ≤ |V| * 2*(1+3*(2*d+h)+2*(2*d+h)^2) := by
  obtain ⟨hx,hv,_⟩ := leafPulse_before (a:=a) hh hd le_rfl
  have h := drive_on_window (leafPulse a h d) ht hx hv (fun _ _ => leafPulse_acceleration hh)
  rw [drive_scale,abs_mul]
  convert mul_le_mul_of_nonneg_left h (abs_nonneg V) using 1; ring


theorem leafPulse_off {a h d t : ℝ} (hh : 0 ≤ h) (hd : 0 ≤ d) (ht : t ∉ Icc a (a+2*d+h)) :
    (leafPulse a h d).displacement t=0 ∧ (leafPulse a h d).speed t=0 ∧ (leafPulse a h d).acceleration t=0 := by
  rcases lt_or_ge t a with ht₀ | ht₀
  · exact leafPulse_before hh hd ht₀.le
  have hlate : a+2*d+h < t := lt_of_not_ge (fun hm => ht ⟨ht₀,hm⟩)
  have hpos := leafPulse_after hh hd hlate.le
  refine ⟨hpos.1,hpos.2,?_⟩
  change (burst a _).acceleration t + ((-2)*(burst (a+d) _).acceleration t + (burst (a+2*d) _).acceleration t) = 0
  simp only [burst_acceleration hh,mem_Ioc]
  simp [show ¬ t ≤ a+h by linarith,show ¬t ≤ a+d+h by linarith,hlate.not_ge]

theorem leaf_drive_quarter {a h d t V : ℝ} (hh : 0 ≤ h) (hd : 0 ≤ d) (hV : |V| ≤ 1/10)
    (hs : 2*d+h ≤ 1/32) : |(scale V (leafPulse a h d)).drive t| ≤ 1/4 := by
  by_cases ht : t ∈ Icc a (a+2*d+h)
  · apply (leafPulse_drive_bound hh hd ht).trans
    have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ 2*d+h) hs 2
    have hm : (1+3*(2*d+h)+2*(2*d+h)^2) ≤ 5/4 := by nlinarith
    nlinarith only [mul_le_mul hV hm (by positivity) (by norm_num : (0:ℝ) ≤ 1/10)]
  · obtain ⟨hx,hv,ha⟩ := leafPulse_off hh hd ht
    rw [drive_scale]
    simp [drive,hx,hv,ha]

end PredictiveMemory.CubicExperiment.PreparedPath
