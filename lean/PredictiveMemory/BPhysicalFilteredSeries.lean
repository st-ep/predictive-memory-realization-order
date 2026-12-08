import PredictiveMemory.BPhysicalWeightedSeries
import PredictiveMemory.BPhysicalFilterSampling
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Coefficientwise integration of the attenuated history. The two return
filters act on precisely the same Fourier deformation that is sampled at
the outer, joint observable. -/

noncomputable section
open Real MeasureTheory Set
namespace PredictiveMemory.BPhysical.WeightedSeries

/-- Exchange bounded measurable Fourier coefficients with a time integral.
The multiplier is allowed to depend on the full elapsed history. -/
theorem integral_value {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsFiniteMeasure μ]
    {G : ℕ → ℝ} (hG : Summable G)
    (a : ℕ → S → ℂ) (ha : ∀ k, AEStronglyMeasurable (a k) μ)
    (hb : ∀ k s, ‖a k s‖ ≤ G k) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (∫ s, value (fun k => a k s) z ∂μ) = value (fun k => ∫ s, a k s ∂μ) z := by
  let F := fun k s => a k s*z^k
  have hnorm (k : ℕ) (s : S) : ‖F k s‖ ≤ G k := by
    simp only [F,norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans (hb k s)
  have hi (k : ℕ) : Integrable (F k) μ :=
    (integrable_const (G k)).mono' ((ha k).mul (aestronglyMeasurable_const)) (.of_forall (hnorm k))
  have hs : Summable (fun k => ∫ s, ‖F k s‖ ∂μ) := by
    apply (hG.mul_left (μ.real univ)).of_nonneg_of_le (fun k => integral_nonneg (fun _ => norm_nonneg _))
    intro k
    have h := integral_mono_ae (hi k).norm (integrable_const (G k)) (.of_forall (hnorm k))
    simpa using h
  rw [show (fun s => value (fun k => a k s) z) = (fun s => ∑' k, F k s) by rfl,
    ← integral_tsum_of_summable_integral_norm hi hs]
  exact tsum_congr fun k => integral_mul_const _ _

/-- A real decay pole has unit mass on the infinite history. On any prefix
it therefore transmits the coefficient majorant without any growth in age. -/
theorem filter_majorant {c β l t : ℝ} (hl : 0 < l) (ht : 0 ≤ t)
    {G : ℕ → ℝ} (hG : Summable fun k => G k*weight c β k) (hn : ∀ k, 0 ≤ G k)
    (a : ℕ → ℝ → ℂ) (hb : ∀ k s, ‖a k s‖ ≤ G k) :
    Summable (term c β (fun k => FilterSampling.response l (a k) t)) ∧
      mass c β (fun k => FilterSampling.response l (a k) t) ≤ ∑' k, G k*weight c β k := by
  have h (k : ℕ) : term c β (fun k => FilterSampling.response l (a k) t) k ≤ G k*weight c β k := by
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    have h0 := FilterSampling.response_bound (l:=(l:ℂ)) (by simpa using hl) ht (hn k) (fun s _ => hb k s)
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl,hl.ne'] using h0
  have hs := hG.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (exp_pos _).le) h
  exact ⟨hs,hs.tsum_mono hG h⟩

/-- Evaluation commutes with the actual from-rest filter for every time and
every small attenuation node, including at one. -/
theorem filter_value {c β l t : ℝ} (hc : 0 ≤ c) (hl : 0 < l) (ht : 0 ≤ t)
    {G : ℕ → ℝ} (hG : Summable fun k => G k*weight c β k) (hn : ∀ k, 0 ≤ G k)
    (a : ℕ → ℝ → ℂ) (ha : ∀ k, AEStronglyMeasurable (a k) volume)
    (hb : ∀ k s, ‖a k s‖ ≤ G k) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    FilterSampling.response l (fun s => value (fun k => a k s) z) t =
      value (fun k => FilterSampling.response l (a k) t) z := by
  let K := fun s : ℝ => (l:ℂ)*Complex.exp (-(l:ℂ)*(max 0 (t-s):ℝ))
  have hK : Continuous K := by dsimp [K]; fun_prop
  have hKb (s : ℝ) : ‖K s‖ ≤ l := by
    simp only [K,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl,Complex.norm_exp]
    apply mul_le_of_le_one_right hl.le
    apply exp_le_one_iff.mpr
    simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.neg_im,Complex.ofReal_im,
      neg_zero,zero_mul,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) (le_max_left ..)
  have hG' : Summable G := hG.of_nonneg_of_le hn (fun k => le_mul_of_one_le_right (hn k) (weight_ge_one hc β k))
  let μ := volume.restrict (Ioc 0 t)
  have h := integral_value μ (hG'.mul_left l)
    (fun k s => K s*a k s) (fun k => hK.aestronglyMeasurable.mul (ha k).restrict)
    (fun k s => by rw [norm_mul]; exact mul_le_mul (hKb s) (hb k s) (norm_nonneg _) hl.le) hz
  have he (s : ℝ) : K s * value (fun k => a k s) z = value (fun k => K s*a k s) z := by
    simp only [value,← tsum_mul_left,mul_assoc]
  simp only [FilterSampling.response,intervalIntegral.integral_of_le ht]
  change (∫ s, K s*value (fun k => a k s) z ∂μ) = _
  simp_rw [he]
  exact h

end PredictiveMemory.BPhysical.WeightedSeries
