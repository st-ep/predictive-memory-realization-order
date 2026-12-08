import PredictiveMemory.Restart
import PredictiveMemory.BPhysicalTransfer

/-! Scalar handoff for the smoothed rate in Appendix I.
Use the exponential convolution at the cut. An initial segment of the
future is charged in absolute rate mass, and the remainder in rate difference. -/

noncomputable section
open Set Real MeasureTheory Filter
open scoped NNReal Topology
namespace PredictiveMemory.CubicExperiment

/-- Replacing one smoothing kernel by another costs its L¹ error times
the essential bound on the rate, uniformly over the observation horizon. -/
theorem smoothing_error {κ f : ℝ → ℝ} {a M Δ t : ℝ} (ht : 0 ≤ t)
    (hκ : Continuous κ) (hf : IntervalIntegrable f volume 0 t)
    (hM : 0 ≤ M) (hbound : ∀ᵐ q : ℝ, q ∈ Icc 0 t → |f q| ≤ M)
    (hΔ : (∫ q in (0:ℝ)..t, |κ q - exp (-a*q)|) ≤ Δ) :
    |(∫ q in (0:ℝ)..t, κ (t-q)*f q) - Bilinear.response a 0 f t| ≤ Δ*M := by
  let k := fun s => κ s - exp (-a*s)
  have hk : Continuous k := hκ.sub (by fun_prop)
  have hflip : Continuous (fun q : ℝ => t-q) := continuous_const.sub continuous_id
  have hleft : IntervalIntegrable (fun q => κ (t-q) * f q) volume 0 t := hf.continuousOn_mul (hκ.comp hflip).continuousOn
  have hright : IntervalIntegrable (fun q => exp (-a*(t-q)) * f q) volume 0 t := hf.continuousOn_mul (g := fun s => exp (-a*(t-s))) (by fun_prop)
  have hsub : (fun s => κ (t-s) * f s - exp (-a*(t-s)) * f s) = (fun s => k (t-s) * f s) :=
    funext fun s => (sub_mul ..).symm
  rw [Bilinear.response_duhamel, mul_zero, zero_add, ← intervalIntegral.integral_sub hleft hright,
    hsub]
  apply (intervalIntegral.abs_integral_le_integral_abs ht).trans
  calc
    _ ≤ ∫ q in (0:ℝ)..t, |k (t-q)| * M := by
      apply intervalIntegral.integral_mono_ae_restrict ht
        (hf.continuousOn_mul (hk.comp hflip).continuousOn).abs
        (((hk.comp hflip).abs.mul continuous_const).intervalIntegrable ..)
      apply (ae_restrict_iff' measurableSet_Icc).mpr
      filter_upwards [hbound] with q hq hqt
      exact (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hq hqt) (abs_nonneg _))
    _ = (∫ q in (0:ℝ)..t, |k q|) * M := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_sub_left (fun q => |k q|)]
      simp
    _ ≤ Δ*M := mul_le_mul_of_nonneg_right hΔ hM

/-- Difference of two exponential convolutions from the same initial value,
with peak norm bounded by the absolute mass of the forcing difference. -/
theorem response_difference {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (f g : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 t) (hg : IntervalIntegrable g volume 0 t) :
    |Bilinear.response a 0 f t - Bilinear.response a 0 g t| ≤
      ∫ q in (0:ℝ)..t, |f q-g q| := by
  let e := fun s => exp (-a*(t-s))
  have he : Continuous e := by unfold e; fun_prop
  rw [Bilinear.response_duhamel, Bilinear.response_duhamel, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub (hf.continuousOn_mul he.continuousOn) (hg.continuousOn_mul he.continuousOn)]
  apply (intervalIntegral.abs_integral_le_integral_abs ht).trans
  apply intervalIntegral.integral_mono_on ht
    (((hf.continuousOn_mul he.continuousOn).sub (hg.continuousOn_mul he.continuousOn)).abs) (hf.sub hg).abs
  intro s hs
  rw [← mul_sub, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr ha) (sub_nonneg.mpr hs.2)))

private def zeroFuture : Input 1 := inputOf ⟨fun _ => ⟨0,zero_mem_cube 1⟩,measurable_const⟩

def rateMessage (a : ℝ) (φ : Input 1 → ℝ → ℝ) (T : ℝ≥0) (x : Past 1 T) : ℝ :=
  Bilinear.response a 0 (φ (concat T x zeroFuture)) T

private theorem handoff_arithmetic {y z A f g η b c : ℝ}
    (hy : |y - (A+f)| ≤ η) (hz : |z-g| ≤ η) (hfg : |f-g| ≤ b+c) :
    |A+z-y| ≤ 2*η+b+c := by
  rw [abs_le] at hy hz hfg ⊢
  constructor <;> linarith [hy.1,hy.2,hz.1,hz.2,hfg.1,hfg.2]

/-- A single scalar message handles every cut. Both the true score and
the score of the future from rest may pay one kernel approximation error. -/
theorem smoothed_scalar_handoff {P : Ensemble 8 1} {Y : Input 1 → ℝ≥0 → ℝ}
    {a D δ smoothing early late : ℝ} (ha : 0 ≤ a) (hD : 0 < D)
    (φ : Input 1 → ℝ → ℝ) (hφ : ∀ u l r, IntervalIntegrable (φ u) volume l r)
    (hphysical : BPhysical.Approximates P Y D δ)
    (hsmooth : ∀ u (t : ℝ≥0), |Y u t - Bilinear.response a 0 (φ u) t| ≤ smoothing)
    (hprefix : ∀ T x v, Bilinear.response a 0 (φ (concat T x v)) T = rateMessage a φ T x)
    (hcontinuous : ∀ T x (τ : ℝ), 0 < τ → ∃ κ : ℝ, 0 < κ ∧ ∀ x', pastDist x x' < κ →
      dist (rateMessage a φ T x) (rateMessage a φ T x') < τ)
    (H : ℝ≥0)
    (hearly : ∀ T x v (t : ℝ≥0), (∫ q in (0:ℝ)..min (t:ℝ) H,
      |φ (concat T x v) (T+q) - φ v q|) ≤ early)
    (hlate : ∀ T x v (t : ℝ≥0), (∫ q in min (t:ℝ) H..t,
      |φ (concat T x v) (T+q) - φ v q|) ≤ late) :
    StaticFeasible P ((2*smoothing+early+late+δ)/D) 1 := by
  let E := fun (T : ℝ≥0) (x : Past 1 T) (_ : Fin 1) => rateMessage a φ T x
  let G := fun (q : State 1) (v : Input 1) (t : ℝ≥0) => exp (-a*t)*q 0 + Y v t
  apply hphysical.scalarHandoff hD E G
  · intro T x τ hτ
    obtain ⟨κ,hκ,h⟩ := hcontinuous T x τ hτ
    exact ⟨κ,hκ,fun y hy => (dist_pi_lt_iff hτ).mpr (fun _ => h y hy)⟩
  · intro v t
    exact ((continuous_const.mul (continuous_apply (0:Fin 1))).add continuous_const).continuousOn
  · intro T x v t
    let w := concat T x v
    let f := fun b : ℝ => φ w (T+b)
    have hf (l r : ℝ) : IntervalIntegrable f volume l r := by
      simpa [f,add_comm (T:ℝ)] using (hφ w (l+T) (r+T)).comp_add_right T
    have hadd := Bilinear.response_restart a 0 (T:ℝ) (t:ℝ) (φ w) (hφ w)
    change Bilinear.response a 0 (φ w) ((T:ℝ)+t) =
      Bilinear.response a (Bilinear.response a 0 (φ w) T) f t at hadd
    have hlin : Bilinear.response a (Bilinear.response a 0 (φ w) T) f t =
        exp (-a*t)*rateMessage a φ T x + Bilinear.response a 0 f t := by
      rw [hprefix, Bilinear.response_duhamel, Bilinear.response_duhamel, mul_zero, zero_add]
    have split := intervalIntegral.integral_add_adjacent_intervals
      ((hf 0 (min (t:ℝ) H)).sub (hφ v 0 _)).abs ((hf (min (t:ℝ) H) t).sub (hφ v _ t)).abs
    have hd := response_difference ha t.2 f (φ v) (hf 0 t) (hφ v _ _)
    have hbound := hd.trans (split.ge.trans (add_le_add (hearly T x v t) (hlate T x v t)))
    have hactual := hsmooth w (T+t)
    rw [NNReal.coe_add,hadd,hlin] at hactual
    have hrest := hsmooth v t
    change |exp (-a*t)*rateMessage a φ T x + Y v t - Y w (T+t)| ≤ _
    exact handoff_arithmetic hactual hrest hbound

end PredictiveMemory.CubicExperiment
