import PredictiveMemory.Population
import PredictiveMemory.Tail

noncomputable section
open Set MeasureTheory Filter Real
open scoped NNReal Topology

namespace PredictiveMemory.Bilinear

/-- A scalar representative, for manipulating Lebesgue integrals on the real line. -/
@[ext] structure Wave where
  val : ℝ → ℝ
  measurable : Measurable val
  bounded : ∀ s, |val s| ≤ 1

namespace Wave

def ofRaw (u : RawInput 1) : Wave where
  val t := (u.val t).val 0
  measurable := (measurable_pi_apply 0).comp (measurable_subtype_coe.comp u.property)
  bounded t := (u.val t).property 0

theorem int (w : Wave) (a b : ℝ) : IntervalIntegrable w.val volume a b := by
  rw [intervalIntegrable_iff']
  exact IntegrableOn.of_bound isCompact_uIcc.measure_lt_top w.measurable.aestronglyMeasurable 1
    (.of_forall fun s => by simpa [Real.norm_eq_abs] using w.bounded s)

theorem age_int (w : Wave) (K : DelayKernel) (t a b : ℝ) :
    IntervalIntegrable (fun v => K.eval v * w.val (t-v)) volume a b := by
  let w' : Wave := ⟨fun v => w.val (t-v), w.measurable.comp (measurable_const.sub measurable_id),
    fun v => w.bounded _⟩
  exact (w'.int a b).continuousOn_mul K.eval_continuous.continuousOn

theorem conv_bound (w : Wave) (K : DelayKernel) {t : ℝ} (ht : 0 ≤ t) :
    |convolve K.eval w.val t| ≤ 1 := by
  have hi := w.age_int K t 0 t
  have hm := intervalIntegral.integral_mono_on ht hi.abs (K.eval_continuous.intervalIntegrable ..)
    (fun s hs => show |K.eval s * w.val (t-s)| ≤ K.eval s by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ K.eval s from K.nonneg s hs.1)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (w.bounded _) (K.nonneg s hs.1))
  have h := (intervalIntegral.abs_integral_le_integral_abs (f := fun s => K.eval s * w.val (t-s)) ht).trans hm
  apply h.trans
  rw [intervalIntegral.integral_of_le ht, ← K.mass_one]
  apply setIntegral_mono_set K.integrable _ Ioc_subset_Ioi_self.eventuallyLE
  exact (ae_restrict_mem measurableSet_Ioi).mono (fun s hs => K.nonneg s hs.le)

theorem continuous_convolve (w : Wave) (K : DelayKernel) : Continuous (convolve K.eval w.val) := by
  have he : convolve K.eval w.val = fun t => ∑ i, K.coeff i * response (K.rate i) 0 w.val t := by
    funext t
    simpa only [DelayKernel.eval, exponentialSum, one_mul, mul_one] using
      (aggregate_convolution K.rate K.coeff K.coeff (fun _ => 1) 1 t w.val (w.int 0 t)
        (by simp)).symm
  rw [he]
  apply continuous_finset_sum
  intro i _
  apply continuous_const.mul
  unfold response
  exact (by fun_prop : Continuous (fun t : ℝ => exp (-K.rate i * t))).mul
    (continuous_const.add (intervalIntegral.continuous_primitive
      (fun a b => (w.int a b).continuousOn_mul (g := fun s => exp (K.rate i * s)) (by fun_prop)) 0))

def drive (w : Wave) (K : DelayKernel) (s : ℝ) :=
  gain K * w.val s * convolve K.eval w.val s

theorem drive_int (w : Wave) (K : DelayKernel) (a b : ℝ) :
    IntervalIntegrable (w.drive K) volume a b :=
  ((w.int a b).const_mul _).mul_continuousOn (w.continuous_convolve K).continuousOn

def value (w : Wave) (K : DelayKernel) (t : ℝ) := response 1 0 (w.drive K) t

/-- The causal convolution expressed in absolute input time. -/
theorem conv_time (w : Wave) (K : DelayKernel) (t : ℝ) :
    convolve K.eval w.val t = ∫ s in 0..t, K.eval (t-s) * w.val s := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := t)
    (fun s => K.eval (t-s) * w.val s) t
  simpa [convolve] using h

theorem value_congr {w v : Wave} (K : DelayKernel) {t : ℝ} (ht : 0 ≤ t)
    (h : w.val =ᵐ[volume.restrict (Icc 0 t)] v.val) : w.value K t = v.value K t := by
  have hc (s : ℝ) (hs : s ∈ Icc 0 t) : convolve K.eval w.val s = convolve K.eval v.val s := by
    rw [conv_time, conv_time]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hs.1]
    apply (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)) h).mono
    intro b hb; dsimp only; rw [hb]
  unfold value response
  congr 2
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le ht]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self h,
    ae_restrict_mem measurableSet_Ioc] with s hs hst
  simp only [drive, hs, hc s (Ioc_subset_Icc_self hst)]

theorem raw_output (K : DelayKernel) (w : RawInput 1) (t : ℝ≥0) :
    output (population K) (inputOf w) t = (ofRaw w).value K t := by
  rw [output_convolution]
  apply value_congr (w := ofRaw (inputRep (inputOf w))) K t.coe_nonneg
  have he : (inputRep (inputOf w)).val =ᵐ[volume.restrict (Ici (0:ℝ))] w.val :=
    Quotient.mk_out (s := inputSetoid 1 _) w
  exact (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self he).mono
    (fun s hs => congrArg (fun z : Control 1 => z.val 0) hs)

end Wave
end PredictiveMemory.Bilinear
