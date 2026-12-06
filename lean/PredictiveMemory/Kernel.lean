import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Concentrated finite exponential densities

For the fixed-ratio example and the single-sequence example in Section 3,
the degree and coefficient cost may depend on both the delay and the moment
tolerance. This file proves the qualitative existence needed by both.

A vector orthogonal to the exponentials in a band defines a signed density
whose Laplace transform vanishes on an interval. Apply analytic continuation
to the positive and negative parts of a tilt and use characteristic-function
uniqueness. The exponentials thus span a dense subspace of real L².

The quadratic functional with weight exp(−t/2)(δ−|t−H|) is continuous
and positive on the indicator of a short interval near H. It is therefore
positive on a finite exponential sum in the dense span. Multiplying the sum
by exp(−t/4), squaring and dividing by its mass gives a probability kernel
with first absolute moment at most δ and rates in the required band.
-/

noncomputable section

open Set Filter MeasureTheory Real
open scoped BigOperators

namespace PredictiveMemory

def exponentialSum {N : ℕ} (a rate : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∑ i, a i * exp (-rate i * t)

/-- One-sided integrals ignore the endpoint, which is Lebesgue-null. -/
structure DelayKernel where
  N : ℕ
  coeff : Fin N → ℝ
  rate : Fin N → ℝ
  coeff_ne : ∀ i, coeff i ≠ 0
  rate_mem : ∀ i, rate i ∈ Icc (1 : ℝ) 2
  nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ exponentialSum coeff rate t
  mass_one : (∫ t in Ioi (0 : ℝ), exponentialSum coeff rate t) = 1

def DelayKernel.eval (K : DelayKernel) := exponentialSum K.coeff K.rate

def DelayKernel.moment (K : DelayKernel) (H : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), |t - H| * K.eval t

def KernelExistence : Prop :=
  ∀ H δ : ℝ, 0 < H → 0 < δ → ∃ K : DelayKernel, K.moment H ≤ δ

theorem exponentialSum_integrable {N : ℕ} (a rate : Fin N → ℝ) (h : ∀ i, 0 < rate i) :
    IntegrableOn (exponentialSum a rate) (Ioi (0 : ℝ)) := by
  apply integrable_finset_sum
  intro i _
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (h i)) 0).const_mul _

theorem exponentialSum_mass {N : ℕ} (a rate : Fin N → ℝ) (h : ∀ i, 0 < rate i) :
    (∫ t in Ioi (0 : ℝ), exponentialSum a rate t) = ∑ i, a i / rate i := by
  unfold exponentialSum
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (h i))]
    simp [div_eq_mul_inv]
  · intro i _
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (h i)) 0).const_mul _

theorem DelayKernel.integrable (K : DelayKernel) : IntegrableOn K.eval (Ioi 0) :=
  exponentialSum_integrable _ _ (fun i => lt_of_lt_of_le zero_lt_one (K.rate_mem i).1)

theorem exponentialSum_mul_time_integrable {N : ℕ} (a rate : Fin N → ℝ) (h : ∀ i, 0 < rate i) :
    IntegrableOn (fun t => t * exponentialSum a rate t) (Ioi (0 : ℝ)) := by
  simp only [exponentialSum, Finset.mul_sum]
  apply integrable_finset_sum
  intro i _
  have hi : IntegrableOn (fun t : ℝ => t * exp (-rate i * t)) (Ioi 0) := by
    simpa using (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (by norm_num)
      (by norm_num) (h i))
  simpa only [mul_left_comm] using hi.const_mul (a i)

theorem DelayKernel.moment_integrable (K : DelayKernel) (H : ℝ) :
    IntegrableOn (fun t => |t - H| * K.eval t) (Ioi 0) := by
  have ht := exponentialSum_mul_time_integrable K.coeff K.rate
    (fun i => zero_lt_one.trans_le (K.rate_mem i).1)
  have hdiff : IntegrableOn (fun t => (t - H) * K.eval t) (Ioi 0) := by
    simpa [sub_mul, DelayKernel.eval] using ht.sub (K.integrable.const_mul H)
  apply hdiff.abs.congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))] with t ht'
  simp [abs_mul, abs_of_nonneg (K.nonneg _ (le_of_lt ht')), DelayKernel.eval]

/-- Squaring a sum with rates in [1/2,1] produces exactly a finite sum with
rates in [1,2]. The identity is pointwise, including signed coefficients. -/
theorem exponentialSum_square {N : ℕ} (a rate : Fin N → ℝ) (t : ℝ) :
    exponentialSum
      (fun k : Fin (N * N) => a (finProdFinEquiv.symm k).1 * a (finProdFinEquiv.symm k).2)
      (fun k : Fin (N * N) => rate (finProdFinEquiv.symm k).1 + rate (finProdFinEquiv.symm k).2) t
      = (exponentialSum a rate t) ^ 2 := by
  unfold exponentialSum
  rw [← Equiv.sum_comp finProdFinEquiv]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show -(rate i + rate j) * t = -rate i * t + -rate j * t by ring, Real.exp_add]
  ring

/-- Normalize a nonzero square by its mass, without changing its physical
frequency band. The mass is an ordinary convergent integral. -/
def delayKernelOfSquare {N : ℕ} (a rate : Fin N → ℝ) (ha : ∀ i, a i ≠ 0)
    (hrate : ∀ i, rate i ∈ Icc (1 / 2 : ℝ) 1)
    (hZ : 0 < ∫ t in Ioi (0 : ℝ), (exponentialSum a rate t) ^ 2) : DelayKernel := by
  let Z := ∫ t in Ioi (0 : ℝ), (exponentialSum a rate t) ^ 2
  let b : Fin (N * N) → ℝ := fun k => a (finProdFinEquiv.symm k).1 * a (finProdFinEquiv.symm k).2
  let ν : Fin (N * N) → ℝ := fun k => rate (finProdFinEquiv.symm k).1 + rate (finProdFinEquiv.symm k).2
  have heval (t : ℝ) : exponentialSum (fun k => Z⁻¹ * b k) ν t = Z⁻¹ * (exponentialSum a rate t) ^ 2 := by
    rw [← exponentialSum_square]
    simp [exponentialSum, b, ν, Finset.mul_sum, mul_assoc]
  refine ⟨N * N, fun k => Z⁻¹ * b k, ν, ?_, ?_, ?_, ?_⟩
  · exact fun k => mul_ne_zero (inv_ne_zero hZ.ne') (mul_ne_zero (ha _) (ha _))
  · intro k
    exact ⟨by change _ ≤ rate (finProdFinEquiv.symm k).1 + rate (finProdFinEquiv.symm k).2; linarith [(hrate (finProdFinEquiv.symm k).1).1, (hrate (finProdFinEquiv.symm k).2).1],
      by change rate (finProdFinEquiv.symm k).1 + rate (finProdFinEquiv.symm k).2 ≤ _; linarith [(hrate (finProdFinEquiv.symm k).1).2, (hrate (finProdFinEquiv.symm k).2).2]⟩
  · intro t _
    rw [heval]
    exact mul_nonneg (inv_nonneg.mpr hZ.le) (sq_nonneg _)
  · simp_rw [heval]
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hZ.ne'

open Complex ProbabilityTheory
open scoped Topology

/-- Identification of two finite tilted measures from Laplace data on an
open real interval about zero. -/
theorem measure_eq_of_mgf_germ {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {δ : ℝ} (hδ : 0 < δ)
    (hμ : Ioo (-δ) δ ⊆ integrableExpSet id μ)
    (hν : Ioo (-δ) δ ⊆ integrableExpSet id ν)
    (heq : EqOn (mgf id μ) (mgf id ν) (Ioo (-δ) δ)) :
    μ = ν := by
  let S : Set ℂ := {z | z.re ∈ Ioo (-δ) δ}
  have hμ' : AnalyticOnNhd ℂ (complexMGF id μ) S :=
    analyticOnNhd_complexMGF.mono (fun _ hz => interior_maximal hμ isOpen_Ioo hz)
  have hν' : AnalyticOnNhd ℂ (complexMGF id ν) S :=
    analyticOnNhd_complexMGF.mono (fun _ hz => interior_maximal hν isOpen_Ioo hz)
  have hS : IsPreconnected S := (convex_Ioo (-δ) δ).linear_preimage reLm |>.isPreconnected
  have h0 : (0 : ℂ) ∈ S := by
    change -δ < (0 : ℂ).re ∧ (0 : ℂ).re < δ
    simpa using (show -δ < 0 ∧ 0 < δ from ⟨neg_lt_zero.mpr hδ, hδ⟩)
  have hr : ∃ᶠ (x : ℝ) in 𝓝[≠] 0, complexMGF id μ x = complexMGF id ν x := by
    apply Filter.Eventually.frequently
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with x hx
    rw [complexMGF_ofReal, complexMGF_ofReal, heq hx]
  have hc : ∃ᶠ (z : ℂ) in 𝓝[≠] 0, complexMGF id μ z = complexMGF id ν z := by
    rw [frequently_iff_seq_forall] at hr ⊢
    obtain ⟨xs, hx, he⟩ := hr
    refine ⟨fun n => (xs n : ℂ), ?_, he⟩
    rw [tendsto_nhdsWithin_iff] at hx ⊢
    exact ⟨by simpa using Complex.continuous_ofReal.continuousAt.tendsto.comp hx.1,
      by simpa using hx.2⟩
  have he := hμ'.eqOn_of_preconnected_of_frequently_eq hν' hS h0 hc
  apply Measure.ext_of_charFun
  ext t
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  apply he
  simpa [S] using h0

private lemma density_integrand_split (b x y : ℝ) :
    (ENNReal.ofReal y).toReal • Real.exp (b*x) = max (Real.exp (b*x)*y) 0 := by
  rw [smul_eq_mul, ENNReal.toReal_ofReal']
  rw [mul_comm, mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_zero]

/-- A real density whose exponentially tilted integrals vanish throughout a
neighborhood of zero vanishes almost everywhere. -/
theorem ae_eq_zero_of_laplace_germ {μ : Measure ℝ} {f : ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hint : ∀ b ∈ Ioo (-δ) δ, Integrable (fun x => Real.exp (b*x)*f x) μ)
    (hzero : ∀ b ∈ Ioo (-δ) δ, (∫ x, Real.exp (b*x)*f x ∂μ) = 0) :
    f =ᵐ[μ] 0 := by
  have hz : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hf : Integrable f μ := by simpa using hint 0 hz
  let plus := μ.withDensity fun x => ENNReal.ofReal (f x)
  let minus := μ.withDensity fun x => ENNReal.ofReal (-f x)
  haveI : IsFiniteMeasure plus := isFiniteMeasure_withDensity_ofReal hf.2
  haveI : IsFiniteMeasure minus := isFiniteMeasure_withDensity_ofReal hf.neg.2
  have hp : AEMeasurable (fun x => ENNReal.ofReal (f x)) μ := by fun_prop
  have hm : AEMeasurable (fun x => ENNReal.ofReal (-f x)) μ := by fun_prop
  have hpos (b : ℝ) (hb : b ∈ Ioo (-δ) δ) :
      Integrable (fun x => max (Real.exp (b*x)*f x) 0) μ := (hint b hb).sup (integrable_zero ℝ ℝ μ)
  have hneg (b : ℝ) (hb : b ∈ Ioo (-δ) δ) :
      Integrable (fun x => max (Real.exp (b*x)*-f x) 0) μ := by
    simpa only [mul_neg] using (hint b hb).neg.sup (integrable_zero ℝ ℝ μ)
  have hpm : plus = minus := by
    apply measure_eq_of_mgf_germ hδ
    · intro b hb
      change Integrable _ (μ.withDensity _)
      rw [integrable_withDensity_iff_integrable_smul₀' hp (by simp)]
      simpa only [id_eq, density_integrand_split] using hpos b hb
    · intro b hb
      change Integrable _ (μ.withDensity _)
      rw [integrable_withDensity_iff_integrable_smul₀' hm (by simp)]
      simpa only [id_eq, density_integrand_split] using hneg b hb
    · intro b hb
      unfold mgf plus minus
      rw [integral_withDensity_eq_integral_toReal_smul₀ hp (by simp),
        integral_withDensity_eq_integral_toReal_smul₀ hm (by simp)]
      simp only [id_eq, density_integrand_split]
      apply sub_eq_zero.mp
      rw [← integral_sub (hpos b hb) (hneg b hb)]
      convert hzero b hb using 1
      apply integral_congr_ae
      apply ae_of_all
      intro x
      simp only [mul_neg]
      exact posPart_sub_negPart _
  apply hf.ae_eq_of_withDensityᵥ_eq (integrable_zero ℝ ℝ μ)
  change μ.withDensityᵥ f = μ.withDensityᵥ (0 : ℝ → ℝ)
  rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hf, withDensityᵥ_zero]
  change plus.toSignedMeasure - minus.toSignedMeasure = 0
  simp [hpm]

abbrev HalfRate := Icc (1/2 : ℝ) (3/4)

def halfExp (q : HalfRate) (t : ℝ) := Real.exp (-(q : ℝ)*t)

def halfBasis {μ : Measure ℝ} (hm : ∀ q : HalfRate, MemLp (halfExp q) 2 μ) (q : HalfRate) :=
  (hm q).toLp (halfExp q)

/-- Exponentials from an interval of strictly positive rates separate all
vectors of the real L² space whenever the exponentials belong to that space. -/
theorem halfRate_dense {μ : Measure ℝ} (hm : ∀ q : HalfRate, MemLp (halfExp q) 2 μ) :
    (Submodule.span ℝ (range (halfBasis hm))).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_closure]
  apply le_antisymm _ bot_le
  intro f hf
  rw [Submodule.mem_bot]
  have ht (q : HalfRate) : ∫ t, halfExp q t * f t ∂μ = 0 := by
    have he := Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (mem_range_self q)) hf
    rw [L2.inner_def] at he
    convert he using 1
    apply integral_congr_ae
    filter_upwards [(hm q).coeFn_toLp] with t hq
    change _ = inner ℝ ((hm q).toLp (halfExp q) t) (f t)
    rw [hq, real_inner_comm]
    rfl
  let tilted : ℝ → ℝ := fun t => Real.exp (-(5/8 : ℝ)*t)*f t
  have factor (b : ℝ) (hb : b ∈ Ioo (-(1/8) : ℝ) (1/8)) :
      ∃ q : HalfRate, (fun t => Real.exp (b*t)*tilted t) = fun t => halfExp q t * f t := by
    refine ⟨⟨5/8-b, by constructor <;> linarith [hb.1, hb.2]⟩, ?_⟩
    funext t
    unfold tilted halfExp
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  have htilt : tilted =ᵐ[μ] 0 := by
    apply ae_eq_zero_of_laplace_germ (δ := 1/8) (by norm_num)
    · intro b hb
      obtain ⟨q, hq⟩ := factor b hb
      rw [hq]
      exact (hm q).integrable_mul (Lp.memLp f)
    · intro b hb
      obtain ⟨q, hq⟩ := factor b hb
      change ∫ t, (fun x => Real.exp (b*x)*tilted x) t ∂μ = 0
      rw [hq]
      exact ht q
  apply Lp.ext
  filter_upwards [htilt, Lp.coeFn_zero ℝ 2 μ] with t hz hf0
  rw [hf0]
  exact (mul_eq_zero.mp hz).resolve_left (Real.exp_ne_zero _)

open scoped ENNReal

private abbrev ray : Measure ℝ := volume.restrict (Ioi 0)

private def weight (H δ t : ℝ) := Real.exp (-(1/2:ℝ)*t) * (δ - |t-H|)

private theorem weight_bounded (H δ : ℝ) (hH : 0 < H) (hδ : 0 < δ) :
    MemLp (weight H δ) ∞ ray := by
  apply memLp_top_of_bound (by unfold weight; fun_prop) (δ + H + 2)
  filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  have he : Real.exp (-(1/2:ℝ)*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have het : Real.exp (-(1/2:ℝ)*t)*t ≤ 2 := by
    have hx := Real.add_one_le_exp (t/2)
    have heq : Real.exp (-(1/2:ℝ)*t) * Real.exp (t/2) = 1 := by rw [← Real.exp_add]; ring_nf; simp
    nlinarith [mul_nonneg (Real.exp_pos (-(1/2:ℝ)*t)).le (show 0 ≤ 2*Real.exp (t/2) - t by linarith)]
  have ha : abs (δ - |t-H|) ≤ δ + t + H := calc
    abs (δ - |t-H|) ≤ |δ| + abs (|t-H|) := abs_sub _ _
    _ ≤ δ + t + H := by rw [abs_abs, abs_of_pos hδ]; have := abs_sub t H; rw [abs_of_nonneg ht0, abs_of_pos hH] at this; linarith
  rw [Real.norm_eq_abs, weight, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-(1/2:ℝ)*t) * (δ+t+H) := mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right he hδ.le,mul_le_mul_of_nonneg_right he hH.le]

private def weightedSquare {μ : Measure ℝ} (w : Lp ℝ ∞ μ) (f : Lp ℝ 2 μ) : ℝ :=
  inner ℝ (((ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2 w) f) f

private lemma weightedSquare_continuous {μ : Measure ℝ} (w : Lp ℝ ∞ μ) : Continuous (weightedSquare w) := by
  unfold weightedSquare
  exact (((ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2 w).continuous).inner continuous_id

private lemma weightedSquare_eq {μ : Measure ℝ} (w : Lp ℝ ∞ μ) (f : Lp ℝ 2 μ) :
    weightedSquare w f = ∫ t, w t * (f t) ^ 2 ∂μ := by
  rw [weightedSquare, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r:=2) w f] with t ht
  change inner ℝ (((ContinuousLinearMap.mul ℝ ℝ).holder 2 w f) t) (f t) = _
  rw [ht]
  change f t * (w t * f t) = _
  ring

private lemma positive_square_interval (H δ : ℝ) (hH : 0 < H) (hδ : 0 < δ) :
    ∃ f : Lp ℝ 2 ray, 0 < weightedSquare ((weight_bounded H δ hH hδ).toLp _) f := by
  let s := Ioo H (H + δ/2)
  have hs : MeasurableSet s := measurableSet_Ioo
  have hsr : s ⊆ Ioi (0:ℝ) := fun t ht => lt_trans hH ht.1
  have hv : ray s = ENNReal.ofReal (δ/2) := by
    rw [Measure.restrict_apply hs, inter_eq_left.mpr hsr, Real.volume_Ioo]
    congr 1
    ring
  let f : Lp ℝ 2 ray := indicatorConstLp 2 hs (by rw [hv]; simp) (1:ℝ)
  refine ⟨f, ?_⟩
  rw [weightedSquare_eq]
  have heq : (fun t => ((weight_bounded H δ hH hδ).toLp _ t) * (f t)^2) =ᵐ[ray]
      s.indicator (weight H δ) := by
    filter_upwards [(weight_bounded H δ hH hδ).coeFn_toLp, indicatorConstLp_coeFn (μ:=ray)
      (p:=2) (hs:=hs) (c:=(1:ℝ)) (hμs:= by rw [hv]; simp)] with t hw hf
    rw [hw]
    change _ * ((indicatorConstLp 2 hs _ (1:ℝ)) t)^2 = _
    rw [hf]
    by_cases ht : t ∈ s <;> simp [ht]
  rw [integral_congr_ae heq, integral_indicator hs]
  rw [Measure.restrict_restrict hs, inter_eq_left.mpr hsr]
  have hpos (t : ℝ) (ht : t ∈ s) : 0 < weight H δ t := by
    have htl := ht.1
    have htr := ht.2
    unfold weight
    rw [abs_of_pos (sub_pos.mpr htl)]
    exact mul_pos (Real.exp_pos _) (by linarith)
  apply (setIntegral_pos_iff_support_of_nonneg_ae ?_ ?_).mpr
  · have hsubset : s ⊆ Function.support (weight H δ) := fun t ht => (hpos t ht).ne'
    rw [inter_eq_right.mpr hsubset, Real.volume_Ioo]
    apply ENNReal.ofReal_pos.mpr
    dsimp [s]; linarith
  · filter_upwards [ae_restrict_mem hs] with t ht using (hpos t ht).le
  · have hc : Continuous (weight H δ) := by unfold weight; fun_prop
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

private lemma halfExp_mem (q : HalfRate) : MemLp (halfExp q) 2 (volume.restrict (Ioi 0)) := by
  apply (memLp_two_iff_integrable_sq (by unfold halfExp; fun_prop)).mpr
  have hq := q.property.1
  have he : ∀ t : ℝ, (halfExp q t)^2 = Real.exp ((-(2 * (q:ℝ)))*t) := by
    intro t
    rw [halfExp, ← Real.exp_nat_mul]
    congr 1
    ring
  simp only [he]
  exact integrableOn_exp_mul_Ioi (by linarith) 0

private theorem finset_lp_sum {μ : Measure ℝ} {ι : Type*} (s : Finset ι) (v : ι → Lp ℝ 2 μ) :
    (⇑(∑ i ∈ s, v i)) =ᵐ[μ] fun t => ∑ i ∈ s, v i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lp.coeFn_zero ℝ 2 μ
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (v i) (∑ j ∈ s, v j), ih] with t ht hsum
    exact ht.trans (congrArg (v i t + ·) hsum)

private theorem span_exponential_arrays {μ : Measure ℝ}
    (hm : ∀ q : HalfRate, MemLp (halfExp q) 2 μ) {f : Lp ℝ 2 μ}
    (hf : f ∈ Submodule.span ℝ (range (halfBasis hm))) :
    ∃ N : ℕ, ∃ a : Fin N → ℝ, ∃ rate : Fin N → HalfRate,
      (∀ i, a i ≠ 0) ∧ ⇑f =ᵐ[μ] exponentialSum a (fun i => (rate i : ℝ)) := by
  classical
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  let e := (Fintype.equivFin ↥c.support).symm
  refine ⟨_, fun i => c (e i), fun i => (e i).val, fun i =>
    Finsupp.mem_support_iff.mp (e i).property, ?_⟩
  have heval (t : ℝ) :
      exponentialSum (fun i => c (e i)) (fun i => ((e i).val : ℝ)) t =
        ∑ j ∈ c.support, c j * halfExp j t := by
    unfold exponentialSum halfExp
    rw [← Finset.sum_coe_sort c.support]
    exact e.sum_comp (fun j : ↥c.support => c j * Real.exp (- (j.val : ℝ)*t))
  rw [← hc]
  unfold Finsupp.sum
  have hcoeff (i : HalfRate) : ⇑(c i • halfBasis hm i) =ᵐ[μ] fun t => c i * halfExp i t := by
    filter_upwards [Lp.coeFn_smul (c i) (halfBasis hm i), (hm i).coeFn_toLp] with t ht hx
    exact ht.trans (congrArg (c i * ·) hx)
  filter_upwards [finset_lp_sum c.support (fun i => c i • halfBasis hm i),
    (ae_all_iff.mpr fun i : ↥c.support => hcoeff i)] with t ht h
  rw [ht, heval]
  exact Finset.sum_congr rfl (fun i hi => h ⟨i,hi⟩)

private theorem kernel_of_positive_square_test {N : ℕ} (a r : Fin N → ℝ)
    (ha : ∀ i, a i ≠ 0) (hr : ∀ i, r i ∈ Icc (1/2 : ℝ) 1) (H δ : ℝ) (hδ : 0 < δ)
    (hpos : 0 < ∫ t in Ioi (0:ℝ), (δ - |t-H|) * exponentialSum a r t ^ 2) :
    ∃ K : DelayKernel, K.moment H ≤ δ := by
  let b : Fin (N*N) → ℝ := fun k => a (finProdFinEquiv.symm k).1 * a (finProdFinEquiv.symm k).2
  let ν : Fin (N*N) → ℝ := fun k => r (finProdFinEquiv.symm k).1 + r (finProdFinEquiv.symm k).2
  have hν (k : Fin (N*N)) : 0 < ν k := by
    change 0 < r (finProdFinEquiv.symm k).1 + r (finProdFinEquiv.symm k).2
    linarith [(hr (finProdFinEquiv.symm k).1).1, (hr (finProdFinEquiv.symm k).2).1]
  have hsq : (fun t => exponentialSum a r t ^ 2) = exponentialSum b ν :=
    funext (fun t => (exponentialSum_square a r t).symm)
  have hM : Integrable (fun t => exponentialSum a r t ^ 2) ray := by
    rw [hsq]; exact exponentialSum_integrable b ν hν
  have htM : Integrable (fun t => t * exponentialSum a r t ^ 2) ray := by
    simpa only [← hsq] using exponentialSum_mul_time_integrable b ν hν
  have hA : Integrable (fun t => |t-H| * exponentialSum a r t ^ 2) ray := by
    have h := (htM.sub (hM.const_mul H)).abs
    convert h using 1
    funext t
    simp only [Pi.sub_apply]
    rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (exponentialSum a r t))]
  let Z := ∫ t, exponentialSum a r t ^ 2 ∂ray
  let M := ∫ t, |t-H| * exponentialSum a r t ^ 2 ∂ray
  have hm0 : 0 ≤ M := integral_nonneg fun t => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hineq : 0 < δ*Z-M := by
    simpa only [sub_mul, integral_sub (hM.const_mul δ) hA, integral_const_mul, Z, M] using hpos
  have hz : 0 < Z := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hδ.le h]
  let K := delayKernelOfSquare a r ha hr hz
  refine ⟨K, ?_⟩
  have e (t : ℝ) : K.eval t = Z⁻¹ * exponentialSum a r t ^ 2 := by
    change exponentialSum (fun k => Z⁻¹ * b k) ν t = _
    rw [show exponentialSum a r t ^ 2 = exponentialSum b ν t from congrFun hsq t]
    simp [exponentialSum, Finset.mul_sum, mul_assoc]
  change (∫ t, |t-H| * K.eval t ∂ray) ≤ δ
  simp_rw [e, mul_left_comm (|_-H|) Z⁻¹]
  rw [integral_const_mul]
  change Z⁻¹ * M ≤ δ
  rw [← div_eq_inv_mul, div_le_iff₀ hz]
  linarith

/-- Nonnegative finite exponential densities of mass one with rates in [1,2] can have
arbitrarily small first absolute moment about any fixed positive delay. -/
theorem exists_delay_kernel : KernelExistence := by
  intro H δ hH hδ
  let w := (weight_bounded H δ hH hδ).toLp _
  let V := Submodule.span ℝ (range (halfBasis halfExp_mem))
  have hd : Dense (V : Set (Lp ℝ 2 ray)) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, halfRate_dense]
    rfl
  have hop : IsOpen {v : Lp ℝ 2 ray | 0 < weightedSquare w v} :=
    isOpen_lt continuous_const (weightedSquare_continuous w)
  obtain ⟨f, hf, hp⟩ := hd.exists_mem_open hop (positive_square_interval H δ hH hδ)
  obtain ⟨N, a, rate, ha, heval⟩ := span_exponential_arrays halfExp_mem hf
  let r : Fin N → ℝ := fun i => 1/4 + (rate i : ℝ)
  have hr (i : Fin N) : r i ∈ Icc (1/2:ℝ) 1 := by
    obtain ⟨hi, hi'⟩ := (rate i).property
    constructor <;> change _ ≤ _ <;> dsimp only [r] <;> linarith
  apply kernel_of_positive_square_test a r ha hr H δ hδ
  have shift (t : ℝ) :
      exponentialSum a r t = Real.exp (-(1/4 : ℝ)*t) * exponentialSum a (fun i => (rate i : ℝ)) t := by
    unfold exponentialSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show -r i*t = -(1/4:ℝ)*t + -(rate i : ℝ)*t by dsimp only [r]; ring, Real.exp_add]
    ring
  change 0 < weightedSquare w f at hp
  rw [weightedSquare_eq] at hp
  convert hp using 1
  apply integral_congr_ae
  filter_upwards [heval, (weight_bounded H δ hH hδ).coeFn_toLp] with t hf' hw
  rw [shift, hf']
  change _ = (((weight_bounded H δ hH hδ).toLp _) t) * _
  rw [hw, weight, mul_pow, ← Real.exp_nat_mul]
  norm_num
  ring_nf

end PredictiveMemory
