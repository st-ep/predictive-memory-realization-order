import PredictiveMemory.Wave

noncomputable section
open Set MeasureTheory Real Filter
open scoped NNReal Topology

namespace PredictiveMemory.Bilinear

theorem response_restart (l p T t : ℝ) (f : ℝ → ℝ) (hf : ∀ a b, IntervalIntegrable f volume a b) :
    response l p f (T+t) = response l (response l p f T) (fun b => f (T+b)) t := by
  let g := fun s => exp (l*s) * f s
  have hi a b : IntervalIntegrable g volume a b := (hf a b).continuousOn_mul (by fun_prop)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hi 0 T) (hi T (T+t))
  have hshift := intervalIntegral.integral_comp_add_left (a := 0) (b := t) g T
  simp only [add_zero] at hshift
  have hh : (∫ s in T..(T+t), g s) =
      exp (l*T) * ∫ s in 0..t, exp (l*s) * f (T+s) := by
    rw [← hshift, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    simp [g, mul_add, exp_add, mul_assoc]
  have hfac : exp (-l*T) * exp (l*T) = 1 := by rw [← exp_add]; ring_nf; simp
  change exp (-l*(T+t)) * (p+∫ s in 0..(T+t), g s) = _
  rw [← hsplit, hh]; unfold response
  rw [mul_add (-l) T t, exp_add]
  dsimp only [g]
  linear_combination (exp (-l*t) * ∫ s in 0..t, exp (l*s) * f (T+s)) * hfac

/-- Finite-horizon L¹ gain of the stable scalar filter for two forcings. -/
theorem response_diff (p : ℝ) {f g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t) (hg : IntervalIntegrable g volume 0 t) :
    |response 1 p f t - response 1 p g t| ≤ ∫ s in 0..t, |f s - g s| := by
  let e := fun s : ℝ => exp (-1*(t-s))
  have ec : Continuous e := by unfold e; fun_prop
  rw [response_duhamel, response_duhamel, add_sub_add_left_eq_sub]
  rw [← intervalIntegral.integral_sub (hf.continuousOn_mul ec.continuousOn) (hg.continuousOn_mul ec.continuousOn)]
  apply (intervalIntegral.abs_integral_le_integral_abs ht).trans
  apply intervalIntegral.integral_mono_on ht
    (((hf.continuousOn_mul ec.continuousOn).sub (hg.continuousOn_mul ec.continuousOn)).abs) (hf.sub hg).abs
  intro s hs
  dsimp only [e]
  rw [← mul_sub, abs_mul, abs_of_pos (exp_pos _)]
  apply mul_le_of_le_one_left (abs_nonneg _)
  exact exp_le_one_iff.mpr (by linarith [hs.2])

namespace Wave

def splice (T : ℝ) (a v : Wave) : Wave where
  val s := if s < T then a.val s else v.val (s-T)
  measurable := a.measurable.ite measurableSet_Iio (v.measurable.comp (measurable_id.sub measurable_const))
  bounded s := by split_ifs <;> apply_rules [bounded]

theorem conv_splice (K : DelayKernel) (a v : Wave) {T b : ℝ} (hT : 0 ≤ T) (hb : 0 ≤ b) :
    |convolve K.eval (splice T a v).val (T+b) - convolve K.eval v.val b| ≤ K.tail b := by
  let w := splice T a v
  let f := fun s => K.eval s * w.val (T+b-s)
  have hi x y : IntervalIntegrable f volume x y := w.age_int K _ x y
  have h₁ : (∫ s in 0..b, f s) = convolve K.eval v.val b := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hb] at hs
    simp [f, w, splice, if_neg (show ¬ T+b-s < T by linarith [hs.2]),
      show T+b-s-T = b-s by ring]
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (hi 0 b) (hi b (T+b))
  change |(∫ s in 0..(T+b), f s) - convolve K.eval v.val b| ≤ _
  rw [← h₂, h₁, add_sub_cancel_left]
  have hbt : b ≤ T+b := by linarith
  apply (intervalIntegral.abs_integral_le_integral_abs hbt).trans
  apply (intervalIntegral.integral_mono_on hbt (hi b _).abs (K.eval_continuous.intervalIntegrable ..) ?_).trans
  · rw [intervalIntegral.integral_of_le hbt, K.tail_eq]
    exact setIntegral_mono_set (K.integrable.mono_set (Ioi_subset_Ioi hb))
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => K.nonneg s (hb.trans hs.le)) Ioc_subset_Ioi_self.eventuallyLE
  · intro s hs
    dsimp [f]
    rw [abs_mul, abs_of_nonneg (show 0 ≤ K.eval s from K.nonneg _ (hb.trans hs.1))]
    exact mul_le_of_le_one_right (K.nonneg _ (hb.trans hs.1)) (w.bounded _)

theorem restart_error (K : DelayKernel) (a v : Wave) {T t : ℝ} (hT : 0 ≤ T)
    (ht : 0 ≤ t) (H : ℝ) :
    |(splice T a v).value K (T+t) - response 1 (a.value K T) (v.drive K) t| ≤ gain K * (H + K.moment H) := by
  let w := splice T a v
  have hpre : w.value K T = a.value K T := by
    apply value_congr K hT
    rw [← restrict_Ico_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    simp [w, splice, hs.2]
  have hr := response_restart 1 0 T t (w.drive K) (w.drive_int K)
  change |w.value K (T+t) - _| ≤ _
  change w.value K (T+t) = response 1 (w.value K T) _ _ at hr
  rw [hr, hpre]
  have hi : IntervalIntegrable (fun b => w.drive K (T+b)) volume 0 t := by
    simpa [add_comm] using (w.drive_int K T (T+t)).comp_add_right T
  apply (response_diff (a.value K T) ht hi (v.drive_int K 0 t)).trans
  have hm := intervalIntegral.integral_mono_on ht (hi.sub (v.drive_int K 0 t)).abs
    ((K.tail_continuous.intervalIntegrable 0 t).const_mul (gain K)) (fun s hs => by
      change |gain K * w.val (T+s) * _ - gain K * v.val s * _| ≤ gain K * K.tail s
      have hval : w.val (T+s) = v.val s := by simp [w, splice, not_lt.mpr (le_add_of_nonneg_right hs.1)]
      rw [hval, ← mul_sub, abs_mul, abs_mul, abs_of_pos (gain_pos K), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (gain_pos K).le
      exact (mul_le_of_le_one_left (abs_nonneg _) (v.bounded _)).trans (conv_splice K a v hT hs.1))
  rw [intervalIntegral.integral_const_mul] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (K.tail_budget ht H) (gain_pos K).le)

end Wave
end PredictiveMemory.Bilinear
