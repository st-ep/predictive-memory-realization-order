import PredictiveMemory.CubicBellSpectrum
import PredictiveMemory.BUpperAnalyticIntegral
import PredictiveMemory.BPhysicalCascade

/-! The same real bell used in the ideal output has an entire continuation
of exponential type at most one half. This estimate is uniform in the
number of sinc factors. -/
noncomputable section
open Set Real MeasureTheory Metric
namespace PredictiveMemory.CubicExperiment.SpatialBell

abbrev Spectrum := Icc (-(1/2):ℝ) (1/2)
def extension (μ : Measure Spectrum) (z : ℂ) : ℂ :=
  ∫ ω, Complex.cos (z*(ω.val:ℂ)) ∂μ

theorem cos_norm_bound (z : ℂ) : ‖Complex.cos z‖ ≤ exp |z.im| := by
  rw [Complex.cos,norm_div]
  norm_num only [Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  apply (norm_add_le ..).trans
  simp only [Complex.norm_exp,Complex.mul_I_re,Complex.neg_im,neg_neg]
  linarith only [exp_le_exp.mpr (le_abs_self z.im),exp_le_exp.mpr (neg_le_abs z.im)]

theorem integrand_bound (z : ℂ) (w : Spectrum) : ‖Complex.cos (z*(w.val:ℂ))‖ ≤ exp (|z.im|/2) := by
  apply (cos_norm_bound _).trans (exp_le_exp.mpr ?_)
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,abs_mul]
  exact (mul_le_mul_of_nonneg_left (abs_le.mpr w.2) (abs_nonneg _)).trans_eq (by ring)

theorem extension_bound (μ : Measure Spectrum) [IsProbabilityMeasure μ] (z : ℂ) :
    ‖extension μ z‖ ≤ exp (|z.im|/2) := by
  simpa [extension] using norm_integral_le_of_norm_le_const (ae_of_all μ (integrand_bound z))

theorem extension_entire (μ : Measure Spectrum) [IsProbabilityMeasure μ] :
    Differentiable ℂ (extension μ) := by
  intro p
  let U := ball p 1
  let F := fun (z : ℂ) (w : Spectrum) => Complex.cos (z*(w.val:ℂ))
  have h : DifferentiableOn ℂ (extension μ) U := by
    apply Cubic.holomorphic_integral μ isOpen_ball F
    · intro z; fun_prop
    · intro w; fun_prop
    · intro z hz w
      apply (integrand_bound z w).trans
      apply exp_le_exp.mpr
      change _ ≤ (‖p‖+1)/2
      exact div_le_div_of_nonneg_right ((Complex.abs_im_le_norm z).trans (norm_le_norm_add_const_of_dist_le (mem_ball.mp hz).le)) (by norm_num)
  exact h.differentiableAt (Metric.ball_mem_nhds p zero_lt_one)

theorem real_extension (μ : Measure Spectrum) (t : ℝ) :
    extension μ (t:ℂ) = ((∫ w, cos (t*w.val) ∂μ):ℝ) := by
  simp only [extension,← Complex.ofReal_mul,← Complex.ofReal_cos]
  exact integral_complex_ofReal

/-- Apply the entire bell to an already normalized real scalar field. The
center is real and therefore costs nothing in the tube bound. -/
def field {c β : ℝ} (hc : 0 < c) (m : ℕ) (hr : ∑ j ∈ Finset.range m, radius c β j ≤ 1/4)
    {n : ℕ} {G : ℝ} (g : BPhysical.TubeFunction n G) (center : ℝ) {w : ℝ} (hw : 0 < w) :
    BPhysical.TubeFunction n (exp (G/(2*w))) := by
  let μ := Classical.choose (fourier_probability hc m hr)
  have hm := (Classical.choose_spec (fourier_probability hc m hr)).1
  have he := (Classical.choose_spec (fourier_probability hc m hr)).2
  letI : IsProbabilityMeasure μ := hm
  refine ⟨fun x => value c β m ((g.val x-center)/w),
    fun z => extension μ ((g.ext z-(center:ℂ))/(w:ℂ)),?_,?_,?_⟩
  · apply (extension_entire μ).comp_differentiableOn
    have hg := g.holo
    fun_prop
  · intro z hz
    apply (extension_bound μ _).trans (exp_le_exp.mpr ?_)
    rw [Complex.div_ofReal_im,Complex.sub_im,Complex.ofReal_im,sub_zero,abs_div,abs_of_pos hw]
    calc _ ≤ (G/w)/2 := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ((Complex.abs_im_le_norm _).trans (g.bound z hz)) hw.le) (by norm_num)
         _ = _ := by ring
  · intro x hx
    change extension μ ((g.ext (fun j => (x j : ℂ))-(center:ℂ))/(w:ℂ)) = _
    rw [g.real_eq x hx,← Complex.ofReal_sub,← Complex.ofReal_div,real_extension]
    exact congrArg Complex.ofReal (he _).symm

end PredictiveMemory.CubicExperiment.SpatialBell
