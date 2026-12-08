import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! The one-window width estimate in the scalar handoff proof. The
translation of the spatial bell is arbitrary at each application. -/
noncomputable section
open MeasureTheory Set
namespace PredictiveMemory.CubicExperiment

private theorem interval_mass_le {B : ℝ → ℝ} (hB : Integrable B) (hpos : ∀ x, 0 ≤ B x)
    (a b : ℝ) : (∫ x in a..b, B x) ≤ ∫ x, B x := by
  rcases le_total a b with hab | hba
  · rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_le_integral hB (.of_forall hpos)
  · rw [intervalIntegral.integral_symm]
    linarith [intervalIntegral.integral_nonneg (μ := volume) hba (fun x _ => hpos x),
      integral_nonneg (μ := volume) (f := B) hpos]

/-- A rising address visits a translated width-w bell for total mass O(w),
independently of the center, the cut and the input. -/
theorem bell_width_on_rise (B s v : ℝ → ℝ) (hB : Continuous B) (hI : Integrable B)
    (hB0 : ∀ z, 0 ≤ B z) {a b : ℝ} (hab : a ≤ b) (center : ℝ) {w c : ℝ}
    (hw : 0 < w) (hc : 0 < c) (hs : ∀ t ∈ uIcc a b, HasDerivAt s (2*v t) t)
    (hv : ContinuousOn v (uIcc a b)) (hmin : ∀ t ∈ Icc a b, c ≤ 2*v t) :
    (∫ t in a..b, B ((s t-center)/w)) ≤ (w/c) * ∫ z, B z := by
  let z := fun t => (s t-center)/w
  let dz := fun t => (2*v t)/w
  have hd (t) (ht : t ∈ uIcc a b) : HasDerivAt z (dz t) t := ((hs t ht).sub_const center).div_const w
  have hdc : ContinuousOn dz (uIcc a b) := (continuousOn_const.mul hv).div_const w
  have hzc : ContinuousOn z (uIcc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hbc : ContinuousOn (B ∘ z) (uIcc a b) := hB.comp_continuousOn hzc
  have hsub := intervalIntegral.integral_comp_mul_deriv hd hdc hB
  change (∫ t in a..b, (B ∘ z) t) ≤ _
  calc
    _ ≤ ∫ t in a..b, (w/c) * ((B ∘ z) t * dz t) := by
      apply intervalIntegral.integral_mono_on hab hbc.intervalIntegrable
        (continuousOn_const.mul (hbc.mul hdc)).intervalIntegrable
      intro t ht
      have h1 : 1 ≤ (w/c) * dz t := by
        dsimp [dz]
        rw [div_mul_div_comm,le_div_iff₀ (mul_pos hc hw),one_mul]
        nlinarith only [mul_le_mul_of_nonneg_left (hmin t ht) hw.le]
      change B (z t) ≤ (w/c) * (B (z t) * dz t)
      nlinarith only [mul_le_mul_of_nonneg_right h1 (hB0 (z t))]
    _ = (w/c) * ∫ x in z a..z b, B x := by
      rw [intervalIntegral.integral_const_mul, hsub]
    _ ≤ _ := mul_le_mul_of_nonneg_left (interval_mass_le hI hB0 _ _) (div_nonneg hw.le hc.le)

/-- If the velocity lane is visited anywhere in a sufficiently short
window, the address rises throughout the window. With no visit, the
velocity gate itself bounds the integral, including during holds. -/
theorem gated_bell_on_window (B s v V : ℝ → ℝ) (hB : Continuous B) (hI : Integrable B)
    (hB0 : ∀ z, 0 ≤ B z) (hB1 : ∀ z, B z ≤ 1)
    {a b : ℝ} (hab : a ≤ b) (center lane : ℝ) {w c D band tail : ℝ}
    (hw : 0 < w) (hc : 0 < c) (hD : 0 ≤ D) (htail : 0 ≤ tail)
    (hs : ∀ t ∈ uIcc a b, HasDerivAt s (2*v t) t) (hv : ContinuousOn v (uIcc a b))
    (hlip : ∀ t ∈ Icc a b, ∀ q ∈ Icc a b, |v t-v q| ≤ D*|t-q|)
    (hwindow : c ≤ 2*(lane-band-D*(b-a)))
    (hV : Continuous V) (hV1 : ∀ z, V z ≤ 1) (hoff : ∀ z, band < |z-lane| → V z ≤ tail) :
    (∫ t in a..b, B ((s t-center)/w) * V (v t)) ≤
      (w/c)*(∫ z, B z) + (b-a)*tail := by
  let F := fun t => B ((s t-center)/w)
  have hsc : ContinuousOn s (uIcc a b) := fun t ht => (hs t ht).continuousAt.continuousWithinAt
  have hfc : ContinuousOn F (uIcc a b) := hB.comp_continuousOn ((hsc.sub continuousOn_const).div_const w)
  have hvc := hV.comp_continuousOn hv
  by_cases hit : ∃ q ∈ Icc a b, |v q-lane| ≤ band
  · obtain ⟨q,hq,hqv⟩ := hit
    have hmin (t) (ht : t ∈ Icc a b) : c ≤ 2*v t := by
      have d : |t-q| ≤ b-a := abs_le.mpr ⟨by linarith [ht.1,hq.2], by linarith [ht.2,hq.1]⟩
      have hh := (hlip t ht q hq).trans (mul_le_mul_of_nonneg_left d hD)
      linarith [(abs_le.mp hh).1,(abs_le.mp hqv).1]
    have hle := intervalIntegral.integral_mono_on (μ := volume) hab (hfc.mul hvc).intervalIntegrable
      hfc.intervalIntegrable (fun t _ => mul_le_of_le_one_right (hB0 _) (hV1 (v t)))
    exact hle.trans ((bell_width_on_rise B s v hB hI hB0 hab center hw hc hs hv hmin).trans
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab) htail)))
  · have hle := intervalIntegral.integral_mono_on (μ := volume) hab (hfc.mul hvc).intervalIntegrable
      (g := fun _ => tail) intervalIntegrable_const (fun t ht => calc
        _ ≤ F t * tail := mul_le_mul_of_nonneg_left
          (hoff _ (lt_of_not_ge (fun h => hit ⟨t,ht,h⟩))) (hB0 _)
        _ ≤ tail := mul_le_of_le_one_left htail (hB1 _))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact hle.trans (le_add_of_nonneg_left (mul_nonneg (div_nonneg hw.le hc.le) (integral_nonneg hB0)))

end PredictiveMemory.CubicExperiment
