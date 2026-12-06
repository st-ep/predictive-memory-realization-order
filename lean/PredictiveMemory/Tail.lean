import PredictiveMemory.Kernel
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

noncomputable section
open Real Set MeasureTheory Filter
namespace PredictiveMemory.DelayKernel

def tail (K : DelayKernel) (b : ℝ) := exponentialSum (fun i => K.coeff i / K.rate i) K.rate b

theorem eval_continuous (K : DelayKernel) : Continuous K.eval := by
  unfold eval exponentialSum; fun_prop

theorem tail_continuous (K : DelayKernel) : Continuous K.tail := by
  unfold tail exponentialSum; fun_prop

theorem rate_pos (K : DelayKernel) (i : Fin K.N) : 0 < K.rate i :=
  lt_of_lt_of_le zero_lt_one (K.rate_mem i).1

/-- The signed exponential expression for the survival function has a
nonnegative value because it is the tail of a genuine probability density. -/
theorem tail_eq (K : DelayKernel) (b : ℝ) : K.tail b = ∫ s in Ioi b, K.eval s := by
  unfold tail eval exponentialSum
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (K.rate_pos i))]
    ring
  · intro i _
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (K.rate_pos i)) b).const_mul _

theorem tail_nonneg (K : DelayKernel) {b : ℝ} (hb : 0 ≤ b) : 0 ≤ K.tail b := by
  rw [tail_eq]; apply setIntegral_nonneg measurableSet_Ioi
  intro s hs; exact K.nonneg _ (hb.trans hs.le)

theorem tail_integrable (K : DelayKernel) : IntegrableOn K.tail (Ioi 0) :=
  exponentialSum_integrable _ _ K.rate_pos

theorem tail_total (K : DelayKernel) :
    (∫ s in Ioi 0, K.tail s) = ∫ s in Ioi 0, s * K.eval s := by
  unfold tail
  rw [exponentialSum_mass _ _ K.rate_pos]
  simp only [eval, exponentialSum, Finset.mul_sum]
  have hi (i : Fin K.N) : IntegrableOn (fun t : ℝ => t * exp (-K.rate i * t)) (Ioi 0) := by
    simpa using (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (by norm_num)
      (by norm_num) (K.rate_pos i))
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i _
    simp_rw [mul_left_comm _ (K.coeff i), integral_const_mul]
    have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) (K.rate_pos i)
    norm_num [neg_mul, Real.Gamma_add_one, Real.Gamma_one] at h
    simp_rw [neg_mul, h]
    ring
  · intro i _
    simpa only [mul_left_comm] using (hi i).const_mul (K.coeff i)

theorem tail_budget (K : DelayKernel) {t : ℝ} (ht : 0 ≤ t) (H : ℝ) :
    (∫ b in 0..t, K.tail b) ≤ H + K.moment H := by
  rw [intervalIntegral.integral_of_le ht]
  have h₁ := setIntegral_mono_set K.tail_integrable
    (show 0 ≤ᵐ[volume.restrict (Ioi 0)] K.tail from
      (ae_restrict_mem measurableSet_Ioi).mono (fun b hb => K.tail_nonneg hb.le))
    (show Ioc (0:ℝ) t ⊆ Ioi 0 from Ioc_subset_Ioi_self).eventuallyLE
  apply h₁.trans
  rw [tail_total]
  have hi := exponentialSum_mul_time_integrable K.coeff K.rate K.rate_pos
  have hm := K.moment_integrable H
  have hcmp := setIntegral_mono_on hi ((K.integrable.const_mul H).add hm) measurableSet_Ioi
    (fun s hs => show s * K.eval s ≤ H*K.eval s + |s-H| *K.eval s by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self (s-H)]) (K.nonneg _ hs.le))
  apply hcmp.trans_eq
  change (∫ x in Ioi 0, H * K.eval x + |x - H| * K.eval x) = _
  rw [integral_add (K.integrable.const_mul H) hm, integral_const_mul]
  simp [K.mass_one, moment, eval]

end PredictiveMemory.DelayKernel
