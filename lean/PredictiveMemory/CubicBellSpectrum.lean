import PredictiveMemory.CubicSpatialBell
import PredictiveMemory.BPhysicalQuadrature
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Pi

/-! A compactly supported probability measure for the actual finite spatial
bell, and positive quadrature with the same bounded frequency support. -/
noncomputable section
open Set MeasureTheory Real Finset
namespace PredictiveMemory.CubicExperiment.SpatialBell
private def osc (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*Complex.I)
private def centered (u : unitInterval) : ℝ := 2*u.val-1

private theorem osc_add (x y : ℝ) : osc (x+y)=osc x*osc y := by
  simp [osc,add_mul,Complex.exp_add]

private theorem centered_mean (x : ℝ) : (∫ u : unitInterval, osc (x*centered u)) = (sinc x:ℂ) := by
  by_cases hx : x=0
  · simp [hx,osc]
  have nz : 2*x ≠ 0 := mul_ne_zero (by norm_num) hx
  let f := fun t : ℝ => osc (x*(2*t-1))
  change (∫ u : unitInterval, f u.val) = _
  rw [integral_subtype measurableSet_Icc f,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have eqf : f = fun t => osc ((2*x)*t+(-x)) := by funext t; unfold f; congr 1; ring
  rw [eqf,intervalIntegral.integral_comp_mul_add osc nz]
  simp only [mul_zero,zero_add,mul_one]
  rw [show 2*x+-x=x by ring]
  change (2*x)⁻¹ • (∫ t in -x..x, Complex.exp ((t:ℂ)*Complex.I)) = _
  rw [integral_exp_mul_I_eq_sinc,Complex.real_smul]
  push_cast; field_simp [show (x:ℂ) ≠ 0 by exact_mod_cast hx]

abbrev Samples (m : ℕ) := Fin m → unitInterval × unitInterval

def frequency (c β : ℝ) {m : ℕ} (p : Samples m) : ℝ :=
  ∑ i : Fin m, radius c β i*(centered (p i).1 + centered (p i).2)

theorem frequency_cont (c β : ℝ) (m : ℕ) : Continuous (@frequency c β m) := by
  unfold frequency centered
  fun_prop

theorem frequency_abs {c β : ℝ} (hc : 0 < c) {m : ℕ} (p : Samples m) :
    |frequency c β p| ≤ 2*∑ i ∈ range m, radius c β i := by
  have b (u : unitInterval) : |centered u| ≤ 1 := by
    rw [abs_le]; unfold centered; constructor <;> linarith only [u.2.1,u.2.2]
  rw [frequency,sum_range,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_of_pos (radius_pos hc ..),mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (by linarith only [b (p i).1,b (p i).2])) (radius_pos hc ..).le

private theorem osc_mean (c β : ℝ) (m : ℕ) (x : ℝ) :
    (∫ p : Samples m, osc (x*frequency c β p)) = (value c β m x:ℂ) := by
  let A := fun (i : Fin m) (u : unitInterval) => osc ((radius c β i*x)*centered u)
  have e (p : Samples m) : osc (x*frequency c β p) = ∏ i, A i (p i).1 * A i (p i).2 := by
    rw [frequency,mul_sum]
    have e₁ (i : Fin m) : x*(radius c β i*(centered (p i).1+centered (p i).2))=
        (radius c β i*x)*centered (p i).1+(radius c β i*x)*centered (p i).2 := by ring
    simp_rw [e₁]
    unfold osc A
    push_cast
    rw [sum_mul,Complex.exp_sum]
    apply prod_congr rfl; intro i _; rw [add_mul,Complex.exp_add]; simp [osc]
  simp_rw [e]
  rw [integral_fin_nat_prod_volume_eq_prod (E:=fun _ : Fin m => unitInterval × unitInterval)
    (fun (i : Fin m) (p : unitInterval × unitInterval) => A i p.1*A i p.2)]
  unfold value
  rw [prod_range]
  push_cast
  apply prod_congr rfl
  intro i _
  calc _ = (∫ u, A i u)*(∫ u, A i u) :=
          integral_prod_mul (μ:=volume) (ν:=volume) (A i) (A i)
       _ = _ := by simp only [A,centered_mean,pow_two]

theorem fourier_probability {c β : ℝ} (hc : 0 < c) (m : ℕ)
    (hr : ∑ j ∈ range m, radius c β j ≤ 1/4) :
    ∃ μ : Measure (Icc (-(1/2):ℝ) (1/2)), IsProbabilityMeasure μ ∧
      ∀ x, value c β m x=∫ w, cos (x*w.val) ∂μ := by
  let F : Samples m → Icc (-(1/2):ℝ) (1/2) := fun p => ⟨frequency c β p,by
    apply abs_le.mp
    exact (frequency_abs hc p).trans (by linarith only [hr])⟩
  have fcont : Continuous F := (frequency_cont c β m).subtype_mk _
  let μ := (volume : Measure (Samples m)).map F
  refine ⟨μ,Measure.isProbabilityMeasure_map fcont.measurable.aemeasurable,fun x => ?_⟩
  rw [integral_map fcont.measurable.aemeasurable (by fun_prop : AEStronglyMeasurable (fun w : Icc (-(1/2):ℝ) (1/2) => cos (x*w.val)) μ)]
  have A := congrArg Complex.re (osc_mean c β m x)
  have hint : Integrable (fun p : Samples m => osc (x*frequency c β p)) := by
    apply (integrable_const (1:ℝ)).mono' (by unfold osc; have := frequency_cont c β m; fun_prop)
    exact ae_of_all _ (fun p => (Complex.norm_exp_ofReal_mul_I _).le)
  rw [← RCLike.re_to_complex, ← integral_re hint] at A
  simpa only [osc,Complex.exp_ofReal_mul_I_re,Complex.ofReal_re,RCLike.re_to_complex,F] using A.symm

theorem finite_spectrum {c β : ℝ} (hc : 0 < c) (m : ℕ) (hr : ∑ j ∈ range m, radius c β j ≤ 1/4)
    {δ : ℝ} (hδ : 0 < δ) : ∃ (n : ℕ) (z w : Fin (n+1) → ℝ),
      (∀ i, |z i| ≤ 1/2) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∀ x, |value c β m x-∑ i, w i*cos (x*z i)| ≤ |x| * δ := by
  obtain ⟨μ,hμ,h⟩ := fourier_probability hc m hr
  obtain ⟨n,z,w,_,hz,hw,hs,he⟩ := BPhysical.bell_quadrature (by norm_num : (-(1/2):ℝ) ≤ 1/2) μ hδ
  exact ⟨n,z,w,fun i => abs_le.mpr (hz i),hw,hs,fun x => by rw [h x]; exact he x⟩

end PredictiveMemory.CubicExperiment.SpatialBell
