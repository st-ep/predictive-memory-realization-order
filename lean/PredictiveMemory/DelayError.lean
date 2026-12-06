import PredictiveMemory.Restart
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Set MeasureTheory Real Filter Function
open scoped NNReal Topology

namespace PredictiveMemory.Bilinear.Wave

def ideal (w : Wave) (K : DelayKernel) (H t : ℝ) :=
  response 1 0 (fun b => gain K * w.val b * w.val (b-H)) t

private theorem mul_kernel_int (K : DelayKernel) {f : ℝ → ℝ}
    (hm : Measurable f) {M : ℝ} (h : ∀ s, |f s| ≤ M) :
    IntegrableOn (fun s => K.eval s * f s) (Ioi 0) := by
  apply (K.integrable.abs.mul_const M).mono' (K.eval_continuous.measurable.mul hm).aestronglyMeasurable
  refine .of_forall fun s => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (h s) (abs_nonneg _)

theorem conv_full (K : DelayKernel) (w : Wave) (hw : ∀ s < 0, w.val s = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    convolve K.eval w.val t = ∫ b in Ioi 0, K.eval b * w.val (t-b) := by
  rw [convolve, intervalIntegral.integral_of_le ht]
  symm
  apply setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
  intro s hs
  have hst : t < s := lt_of_not_ge (fun h => hs.2 ⟨hs.1, h⟩)
  simp [hw _ (by linarith : t-s < 0)]

/-- The error is assessed on the true finite-exponential plant. The translation
estimate concerns only the two shifted test waveforms and is integrated against k. -/
theorem physical_delay_error (K : DelayKernel) (w : Wave) (H V : ℝ)
    (hw : ∀ s < 0, w.val s = 0)
    (htrans : ∀ s > 0, (∫ t in (0:ℝ)..1, |w.val (t-s) - w.val (t-H)|) ≤ V*|s-H|) :
    |w.value K 1 - w.ideal K H 1| ≤ gain K * V * K.moment H := by
  let F (t s : ℝ) := K.eval s * |w.val (t-s) - w.val (t-H)|
  have hm : Measurable (uncurry F) := by
    exact (K.eval_continuous.measurable.comp measurable_snd).mul
      (((w.measurable.comp (measurable_fst.sub measurable_snd)).sub
        (w.measurable.comp (measurable_fst.sub measurable_const))).abs)
  have hd (t s : ℝ) : |w.val (t-s) - w.val (t-H)| ≤ 2 := by
    linarith [abs_sub (w.val (t-s)) (w.val (t-H)), w.bounded (t-s), w.bounded (t-H)]
  have hprod : Integrable (uncurry F)
      ((volume.restrict (uIoc (0:ℝ) 1)).prod (volume.restrict (Ioi 0))) := by
    have hconst : IntegrableOn (fun _ : ℝ => (2:ℝ)) (uIoc (0:ℝ) 1) := integrableOn_const (by simp)
    apply (hconst.mul_prod K.integrable.abs).mono' hm.aestronglyMeasurable
    refine .of_forall fun z => ?_
    change ‖K.eval z.2 * |w.val (z.1-z.2) - w.val (z.1-H)|‖ ≤ 2 * |K.eval z.2|
    rw [Real.norm_eq_abs, abs_mul, abs_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hd ..) (abs_nonneg _)
  have hpoint (t : ℝ) (ht : 0 ≤ t) :
      |convolve K.eval w.val t - w.val (t-H)| ≤ ∫ s in Ioi 0, F t s := by
    have h1 : IntegrableOn (fun s => K.eval s * w.val (t-s)) (Ioi 0) := mul_kernel_int K (w.measurable.comp (measurable_const.sub measurable_id)) (fun s => w.bounded (t-s))
    have h2 := K.integrable.mul_const (w.val (t-H))
    have hh : (∫ s in Ioi 0, K.eval s * w.val (t-H)) = w.val (t-H) := by
      rw [integral_mul_const]; simp [DelayKernel.eval, K.mass_one]
    rw [conv_full K w hw ht, ← hh, ← integral_sub h1 h2]
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm (μ := volume.restrict (Ioi 0))
      (fun s => K.eval s * w.val (t-s) - K.eval s * w.val (t-H))).trans_eq
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    dsimp only [F]
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ K.eval s from K.nonneg s hs.le)]
  have hi : IntervalIntegrable (fun t => gain K * w.val t * w.val (t-H)) volume 0 1 := by
    rw [intervalIntegrable_iff']
    apply IntegrableOn.of_bound isCompact_uIcc.measure_lt_top
      ((measurable_const.mul w.measurable).mul (w.measurable.comp (measurable_id.sub measurable_const))).aestronglyMeasurable (gain K)
    exact .of_forall fun s => by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (gain_pos K)]
      calc
        _ ≤ gain K * 1 * 1 := by gcongr <;> first | exact w.bounded _ | positivity [gain_pos K]
        _ = _ := by ring
  have hInt : IntervalIntegrable (fun t => ∫ s in Ioi 0, F t s) volume 0 1 :=
    intervalIntegrable_iff.mpr hprod.integral_prod_left
  apply (response_diff 0 (by norm_num : (0:ℝ) ≤ 1) (w.drive_int K 0 1) hi).trans
  apply (intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) ((w.drive_int K 0 1).sub hi).abs
    (hInt.const_mul (gain K)) ?_).trans
  · rw [intervalIntegral.integral_const_mul, intervalIntegral_integral_swap hprod]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (gain_pos K).le
    simp only [F, intervalIntegral.integral_const_mul]
    rw [DelayKernel.moment, ← integral_const_mul]
    have hleft : IntegrableOn (fun s => K.eval s * ∫ t in (0:ℝ)..1, |w.val (t-s)-w.val (t-H)|) (Ioi 0) := by
      simpa only [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1), F, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
        integral_const_mul, Function.uncurry] using hprod.integral_prod_right
    apply setIntegral_mono_on hleft ((K.moment_integrable H).const_mul V) measurableSet_Ioi
    intro s hs
    calc
      _ ≤ K.eval s * (V*|s-H|) := mul_le_mul_of_nonneg_left (htrans s hs) (K.nonneg _ hs.le)
      _ = _ := by ring
  · intro t ht
    change |gain K * w.val t * _ - gain K * w.val t * _| ≤ _
    rw [← mul_sub, abs_mul, abs_mul, abs_of_pos (gain_pos K), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (gain_pos K).le
    exact (mul_le_of_le_one_left (abs_nonneg _) (w.bounded _)).trans (hpoint t ht.1)

end PredictiveMemory.Bilinear.Wave
