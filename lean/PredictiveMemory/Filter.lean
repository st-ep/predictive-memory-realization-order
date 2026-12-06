import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

noncomputable section
open Set MeasureTheory Filter Real

namespace PredictiveMemory.Bilinear

/-- The solution of a scalar leaky filter with initial value x₀ and forcing f. -/
def response (l x₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  exp (-l * t) * (x₀ + ∫ s in 0..t, exp (l * s) * f s)

@[simp] theorem response_zero (l x₀ : ℝ) (f : ℝ → ℝ) :
    response l x₀ f 0 = x₀ := by simp [response]

private theorem ac_smooth {f : ℝ → ℝ} (h : ContDiff ℝ 1 f) (a b : ℝ) :
    AbsolutelyContinuousOnInterval f a b := by
  obtain ⟨K, hK⟩ := h.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_Icc (min a b) (max a b)) isCompact_Icc
  exact hK.absolutelyContinuousOnInterval

theorem response_ac (l x₀ : ℝ) {f : ℝ → ℝ} {t : ℝ}
    (hf : IntervalIntegrable f volume 0 t) :
    AbsolutelyContinuousOnInterval (response l x₀ f) 0 t := by
  have hI := (hf.continuousOn_mul (g := fun s => exp (l*s)) (by fun_prop)).absolutelyContinuousOnInterval_intervalIntegral
    (c := 0) (by simp)
  exact (ac_smooth (f := fun s => exp (-l*s)) (by fun_prop) 0 t).fun_mul
    ((ac_smooth (f := fun _ => x₀) (by fun_prop) 0 t).fun_add hI)

theorem response_deriv (l x₀ : ℝ) {f : ℝ → ℝ} {t : ℝ}
    (hf : IntervalIntegrable f volume 0 t) :
    ∀ᵐ s : ℝ, s ∈ uIcc 0 t →
      HasDerivAt (response l x₀ f) (-l * response l x₀ f s + f s) s := by
  have hI := (hf.continuousOn_mul (g := fun s => exp (l*s)) (by fun_prop)).ae_hasDerivAt_integral
  filter_upwards [hI] with s hs
  intro hst
  have h₁ := (((hasDerivAt_id s).const_mul (-l)).exp)
  have h₂ := (hs hst 0 (by simp)).const_add x₀
  have h := h₁.mul h₂
  have hc : exp (-l*s) * exp (l*s) = 1 := by rw [← exp_add]; ring_nf; simp
  convert h using 1
  dsimp [response]
  nlinarith only [congrArg (fun q : ℝ => q * f s) hc]

/-- The formula solves the integral equation, also for discontinuous measurable forcing. -/
theorem response_integral (l x₀ : ℝ) {f : ℝ → ℝ} {t : ℝ}
    (hf : IntervalIntegrable f volume 0 t) :
    response l x₀ f t = x₀ + ∫ s in 0..t, -l * response l x₀ f s + f s := by
  have h := (response_ac l x₀ hf).integral_deriv_eq_sub
  have he : (∫ s in 0..t, -l * response l x₀ f s + f s) =
      ∫ s in 0..t, deriv (response l x₀ f) s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [response_deriv l x₀ hf] with s hs hst
    exact (hs (Ioc_subset_Icc_self hst)).deriv.symm
  rw [he, h, response_zero]
  ring

theorem response_duhamel (l x₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    response l x₀ f t = exp (-l*t) * x₀ + ∫ s in 0..t, exp (-l*(t-s)) * f s := by
  unfold response
  rw [mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [← mul_assoc, ← exp_add]
  ring_nf

/-- The invariant interval estimate uses positivity and the exact mass of the exponential. -/
theorem response_bound {l x₀ M t : ℝ} {f : ℝ → ℝ} (ht : 0 ≤ t)
    (hx : |x₀| ≤ M) (hf : IntervalIntegrable f volume 0 t)
    (hbound : ∀ s ∈ Icc 0 t, |f s| ≤ l*M) : |response l x₀ f t| ≤ M := by
  have hexp : ∀ s, HasDerivAt (fun b : ℝ => exp (-l*(t-b)) * M)
      (exp (-l*(t-s)) * (l*M)) s := by
    intro s
    convert ((((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-l)).exp.mul_const M) using 1
    dsimp
    ring
  have hmass := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := t) (fun s _ => hexp s) (by apply Continuous.intervalIntegrable; fun_prop)
  have hmul := hf.continuousOn_mul (g := fun s => exp (-l*(t-s))) (by fun_prop)
  have hb := intervalIntegral.integral_mono_on ht hmul.abs
    (show IntervalIntegrable (fun s => exp (-l*(t-s)) * (l*M)) volume 0 t from
      (by fun_prop : Continuous _).intervalIntegrable ..) (fun s hs => by
        rw [abs_mul, abs_of_pos (exp_pos _)]
        gcongr
        exact hbound s hs)
  rw [response_duhamel]
  have htri := abs_add_le (exp (-l*t) * x₀) (∫ s in 0..t, exp (-l*(t-s)) * f s)
  rw [abs_mul, abs_of_pos (exp_pos _)] at htri
  simp only [sub_self, mul_zero, exp_zero, one_mul, sub_zero] at hmass
  exact htri.trans (by linarith [mul_le_mul_of_nonneg_left hx (exp_pos (-l*t)).le,
    (intervalIntegral.abs_integral_le_integral_abs (f := fun s => exp (-l*(t-s)) * f s) ht).trans hb])

/-- Convolution in the age variable; negative input times are understood to be zero. -/
def convolve (k u : ℝ → ℝ) (t : ℝ) := ∫ b in 0..t, k b * u (t-b)

theorem response_eq_convolve (l : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    response l 0 u t = convolve (fun b => exp (-l*b)) u t := by
  rw [response_duhamel, mul_zero, zero_add]
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
    (fun b => exp (-l*b) * u (t-b)) t
  simpa [convolve] using h

/-- The weighted first coordinates are exactly the finite exponential convolution.
The same representative u drives every term. -/
theorem aggregate_convolution {N : ℕ} (l a w c : Fin N → ℝ) (γ t : ℝ) (u : ℝ → ℝ)
    (hu : IntervalIntegrable u volume 0 t) (hcoeff : ∀ i, w i * c i = γ * a i) :
    (∑ i, w i * c i * response (l i) 0 u t) =
      γ * convolve (fun b => ∑ i, a i * exp (-l i*b)) u t := by
  have hi (i : Fin N) : IntervalIntegrable (fun s => a i * exp (-l i*(t-s)) * u s) volume 0 t :=
    hu.continuousOn_mul (by fun_prop)
  have hflip := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
    (fun b => (∑ i, a i * exp (-l i*b)) * u (t-b)) t
  simp only [sub_sub_cancel, sub_self, sub_zero] at hflip
  simp only [hcoeff, response_duhamel, mul_zero, zero_add, mul_assoc]
  rw [← Finset.mul_sum, convolve, ← hflip]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finset_sum (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  ring

end PredictiveMemory.Bilinear
