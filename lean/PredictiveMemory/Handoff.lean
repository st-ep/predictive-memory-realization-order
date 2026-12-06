import PredictiveMemory.Restart

noncomputable section
open Set MeasureTheory Real Filter
open scoped NNReal Topology

namespace PredictiveMemory.Bilinear

theorem kernel_bound (K : DelayKernel) {s : ℝ} (hs : 0 ≤ s) : |K.eval s| ≤ budget K := by
  unfold DelayKernel.eval exponentialSum budget
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, abs_of_pos (exp_pos _)]
  apply mul_le_of_le_one_right (abs_nonneg _)
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (K.rate_pos i).le) hs)

namespace Wave

def difference (w v : Wave) (t : ℝ) := ∫ s in 0..t, |w.val s - v.val s|

theorem conv_diff_bound (K : DelayKernel) (w v : Wave) {t : ℝ} (ht : 0 ≤ t) :
    |convolve K.eval w.val t - convolve K.eval v.val t| ≤ budget K * w.difference v t := by
  rw [conv_time, conv_time]
  have hcont : Continuous (fun s => K.eval (t-s)) := K.eval_continuous.comp (continuous_const.sub continuous_id)
  have hi₁ := (w.int 0 t).continuousOn_mul hcont.continuousOn
  have hi₂ := (v.int 0 t).continuousOn_mul hcont.continuousOn
  rw [← intervalIntegral.integral_sub hi₁ hi₂, difference, ← intervalIntegral.integral_const_mul]
  apply (intervalIntegral.abs_integral_le_integral_abs ht).trans
  apply intervalIntegral.integral_mono_on ht (hi₁.sub hi₂).abs (((w.int 0 t).sub (v.int 0 t)).abs.const_mul _)
  intro s hs
  dsimp only
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (kernel_bound K (by linarith [hs.2])) (abs_nonneg _)

theorem difference_mono (w v : Wave) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    w.difference v s ≤ w.difference v t :=
  intervalIntegral.integral_mono_interval le_rfl hs hst (.of_forall fun _ => abs_nonneg _)
    (((w.int 0 t).sub (v.int 0 t)).abs)

theorem value_lipschitz (K : DelayKernel) (w v : Wave) {t : ℝ} (ht : 0 ≤ t) :
    |w.value K t - v.value K t| ≤ gain K * (1 + t*budget K) * w.difference v t := by
  let d := w.difference v t
  have hi := ((w.int 0 t).sub (v.int 0 t)).abs
  apply (response_diff 0 ht (w.drive_int K 0 t) (v.drive_int K 0 t)).trans
  have hm := intervalIntegral.integral_mono_on ht ((w.drive_int K 0 t).sub (v.drive_int K 0 t)).abs
    ((hi.add (intervalIntegrable_const (c := budget K*d))).const_mul (gain K)) (fun s hs => by
      change |w.drive K s - v.drive K s| ≤ gain K * (|w.val s - v.val s| + budget K*d)
      have he : w.drive K s - v.drive K s = gain K *
          ((w.val s - v.val s) * convolve K.eval w.val s +
            v.val s * (convolve K.eval w.val s - convolve K.eval v.val s)) := by unfold drive; ring
      rw [he, abs_mul, abs_of_pos (gain_pos K)]
      apply mul_le_mul_of_nonneg_left _ (gain_pos K).le
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul]
      apply add_le_add
      · exact mul_le_of_le_one_right (abs_nonneg _) (w.conv_bound K hs.1)
      · apply (mul_le_of_le_one_left (abs_nonneg _) (v.bounded _)).trans
        exact (conv_diff_bound K w v hs.1).trans (mul_le_mul_of_nonneg_left
          (w.difference_mono v hs.1 hs.2) (budget_pos K).le))
  apply hm.trans_eq
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_const]
  change gain K * (d + (t-0) • (budget K * d)) = _
  rw [smul_eq_mul]; dsimp [d, difference]; ring

end Wave

/-- The outgoing observer sends only the current signed output. -/
def code (K : DelayKernel) (T : ℝ≥0) (a : Past 1 T) : State 1 :=
  fun _ => (Wave.ofRaw (pastRep a)).value K T

def decoder (K : DelayKernel) (q : State 1) (v : Input 1) (t : ℝ≥0) : ℝ :=
  response 1 (q 0) ((Wave.ofRaw (inputRep v)).drive K) t

/-- The transmitted coordinate is the physical output at the cut under any continuation. -/
theorem code_is_output (K : DelayKernel) (T : ℝ≥0) (a : Past 1 T) (v : Input 1) :
    code K T a 0 = cutOutput (population K) T a v 0 := by
  rw [cutOutput, add_zero, concat, Wave.raw_output]
  apply Wave.value_congr K T.coe_nonneg
  rw [← restrict_Ico_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
  simp [Wave.ofRaw, concatRaw, Set.piecewise, hs.2]

theorem handoff (K : DelayKernel) (H : ℝ) :
    StaticFeasible (population K) (gain K * (H + K.moment H)) 1 := by
  refine ⟨code K, decoder K, ?_, ?_, ?_⟩
  · intro T a η hη
    let C := gain K * (1 + (T:ℝ)*budget K)
    have hC : 0 < C := by dsimp [C]; positivity [gain_pos K, budget_pos K]
    refine ⟨η/C, div_pos hη hC, fun b hb => ?_⟩
    have hl := Wave.value_lipschitz K (Wave.ofRaw (pastRep a)) (Wave.ofRaw (pastRep b)) T.coe_nonneg
    have he : (Wave.ofRaw (pastRep a)).difference (Wave.ofRaw (pastRep b)) T = pastDist a b := by
      rw [Wave.difference, pastDist, intervalIntegral.integral_of_le T.coe_nonneg, integral_Icc_eq_integral_Ioc]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s _
      change |((pastRep a).val s).val 0 - ((pastRep b).val s).val 0| = _
      let x := ((pastRep a).val s).val - ((pastRep b).val s).val
      change |x 0| = ‖x‖
      have heq : (fun _ : Fin 1 => x 0) = x := funext fun i => congrArg x (Subsingleton.elim 0 i)
      calc
        |x 0| = ‖fun _ : Fin 1 => x 0‖ := by simp [Real.norm_eq_abs]
        _ = _ := congrArg norm heq
    rw [he] at hl
    have hb' : C * pastDist a b < η := (lt_div_iff₀' hC).mp hb
    exact (show dist (code K T a) (code K T b) = _ from
      by simp [code, dist_eq_norm, Real.norm_eq_abs, Pi.sub_def]).le.trans_lt (hl.trans_lt hb')
  · intro v t
    apply Continuous.continuousOn
    unfold decoder response; fun_prop
  · intro T a v t
    rw [cutOutput, concat, Wave.raw_output]
    let w := Wave.ofRaw (pastRep a)
    let f := Wave.ofRaw (inputRep v)
    have he : Wave.ofRaw (concatRaw T a v) = Wave.splice T w f := by
      apply Wave.ext
      funext s
      by_cases hs : s < T <;> simp [Wave.ofRaw, concatRaw, Wave.splice, Set.piecewise, hs, w, f]
    rw [he, abs_sub_comm]
    exact Wave.restart_error K w f T.coe_nonneg t.coe_nonneg H

end PredictiveMemory.Bilinear
