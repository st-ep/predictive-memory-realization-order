import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Tactic

/-! Explicit flat functions with Gevrey order arbitrarily close to one.
The disk for the complex Cauchy estimate shrinks in proportion to the
distance to the support boundary. -/
noncomputable section
open Set Real Filter Metric
open scoped Topology
namespace PredictiveMemory.BPhysical.Gevrey

def flat (p : ℕ) (x : ℝ) : ℝ := expNegInvGlue (x^(2*p+1))

theorem smooth (p : ℕ) : ContDiff ℝ (↑(⊤:ℕ∞) : WithTop ℕ∞) (flat p) := by unfold flat; fun_prop

theorem nonpos (p : ℕ) {x : ℝ} (hx : x ≤ 0) : flat p x = 0 := by
  apply expNegInvGlue.zero_of_nonpos
  rw [pow_succ,show 2*p=p*2 by omega,pow_mul]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx

theorem positive (p : ℕ) {x : ℝ} (hx : 0 < x) : flat p x = exp (-(x^(2*p+1))⁻¹) := by
  simp [flat,expNegInvGlue,show ¬x^(2*p+1) ≤ 0 from (pow_pos hx _).not_ge]

private def germ (d : ℕ) (z : ℂ) := Complex.exp (-(z^d)⁻¹)

private theorem germAnalytic (d n : ℕ) {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ (iteratedDeriv n (germ d)) z := by
  induction n with
  | zero =>
    rw [iteratedDeriv_zero]; unfold germ
    exact analyticAt_cexp.comp (((analyticAt_id.pow d).inv (pow_ne_zero _ hz)).neg)
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

private theorem real_eq (p n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv n (flat p) x = (iteratedDeriv n (germ (2*p+1)) (x:ℂ)).re := by
  induction n generalizing x with
  | zero => rw [iteratedDeriv_zero,iteratedDeriv_zero,positive p hx]; simp [germ,← Complex.ofReal_pow,← Complex.ofReal_inv,← Complex.ofReal_neg,← Complex.ofReal_exp]
  | succ n ih =>
    have he : iteratedDeriv n (flat p) =ᶠ[𝓝 x] fun y : ℝ => (iteratedDeriv n (germ (2*p+1)) (y:ℂ)).re :=
      (eventually_gt_nhds hx).mono fun _ h => ih h
    have h := (germAnalytic (2*p+1) n (z:=(x:ℂ)) (by exact_mod_cast hx.ne')).differentiableAt.hasDerivAt.real_of_complex
    rw [iteratedDeriv_succ,iteratedDeriv_succ,he.deriv_eq]
    exact h.deriv

theorem flat_deriv_zero (p n : ℕ) {x : ℝ} (hx : x ≤ 0) : iteratedDeriv n (flat p) x = 0 := by
  have he : EqOn (flat p) (fun _ => (0:ℝ)) (Iio 0) := fun _ h => nonpos p h.le
  have he' : EqOn (iteratedDeriv n (flat p)) (fun _ => (0:ℝ)) (Iio 0) :=
    fun _ h => (he.iteratedDeriv_of_isOpen isOpen_Iio n h).trans iteratedDeriv_fun_const_zero
  apply he'.closure ((smooth p).continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top)) continuous_const
  simpa only [closure_Iio] using hx

private theorem disk (d : ℕ) : ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    ∀ z ∈ closedBall (1:ℂ) q, 1/2 ≤ ((z^d)⁻¹).re := by
  have h : ContinuousAt (fun z : ℂ => ((z^d)⁻¹).re) 1 := by fun_prop (disch := simp)
  have hn := h.eventually (lt_mem_nhds (a:=1/2) (by norm_num : (1:ℝ)/2 < (((1:ℂ)^d)⁻¹).re))
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp hn
  refine ⟨min r (1/2),lt_min hr (by norm_num),(min_le_right _ _).trans_lt (by norm_num),fun z hz =>
    (hs ((closedBall_subset_closedBall (min_le_left ..)) hz)).le⟩

theorem cauchy (p : ℕ) : ∃ q : ℝ, 0 < q ∧ ∀ n : ℕ, ∀ x : ℝ, 0 < x →
    ‖iteratedDeriv n (flat p) x‖ ≤ n.factorial * exp (-(x^(2*p+1))⁻¹/2)/(q*x)^n := by
  let d := 2*p+1
  obtain ⟨q,hq,hq1,hqD⟩ := disk d
  refine ⟨q,hq,?_⟩
  intro n x hx
  have hn {z : ℂ} (hz : z ∈ closedBall (x:ℂ) (q*x)) : z ≠ 0 := by
    intro h; subst z
    simp [mem_closedBall,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx] at hz
    nlinarith [mul_pos (sub_pos.mpr hq1) hx]
  have hdiff : DiffContOnCl ℂ (germ d) (ball (x:ℂ) (q*x)) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have h := germAnalytic d 0 (hn (closure_ball_subset_closedBall hz))
    rw [iteratedDeriv_zero] at h
    exact h.differentiableAt.differentiableWithinAt
  rw [real_eq p n hx]
  apply (Complex.abs_re_le_norm _).trans
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (mul_pos hq hx) hdiff
  intro z hz
  have hs : z/(x:ℂ) ∈ closedBall (1:ℂ) q := by
    rw [mem_closedBall,dist_eq_norm,show z/(x:ℂ)-1=(z-x)/x by field_simp [show (x:ℂ) ≠ 0 by exact_mod_cast hx.ne'], norm_div,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,div_le_iff₀ hx]
    exact (mem_sphere.mp hz).le
  have h := hqD _ hs
  have he : ((z^d)⁻¹).re = (x^d)⁻¹*(((z/(x:ℂ))^d)⁻¹).re := by
    rw [div_pow,inv_div,div_eq_mul_inv,← Complex.ofReal_pow,Complex.re_ofReal_mul]
    field_simp
  dsimp [germ]
  rw [Complex.norm_exp,Complex.neg_re,he]
  apply exp_le_exp.mpr
  change _ ≤ -(x^d)⁻¹/2
  nlinarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (x^d)⁻¹)]

private theorem absorb {x : ℝ} (hx : 0 < x) {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    x⁻¹^n * exp (-(x^d)⁻¹/2) ≤ ((2:ℝ)^n * n.factorial)^((d:ℝ)⁻¹) := by
  let Y := (x^d)⁻¹/2
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hd' : 0 < d := by omega
  have hdn : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hfac : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hterm := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp Y hY n)
  have hsmall : Y^n * exp (-Y) ≤ n.factorial := by
    rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hd'.ne').mp
  rw [rpow_inv_natCast_pow (by positivity) hd'.ne',mul_pow,← exp_nat_mul,
    ← pow_mul,Nat.mul_comm n d,pow_mul,inv_pow]
  have hbase : (x^d)⁻¹ = 2*Y := by dsimp [Y]; ring
  rw [hbase,mul_pow,mul_assoc]
  apply (mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (2:ℝ)^n))
  apply le_trans _ hsmall
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hY _)
  apply exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hdn hY]

/-- Increasing the odd flatness power makes the Gevrey derivative order
arbitrarily close to one. The constant is uniform on the whole real line. -/
theorem derivative_bound (p : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ x : ℝ,
    ‖iteratedDeriv n (flat p) x‖ ≤ C^n*(n.factorial:ℝ)^(1+((2*p+1:ℕ):ℝ)⁻¹) := by
  let d := 2*p+1
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  obtain ⟨q,hq,h⟩ := cauchy p
  refine ⟨2/q,by positivity,?_⟩
  intro n x
  by_cases hx : 0 < x
  · have hfac : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hsmall := absorb hx hd n
    have hpow : ((2:ℝ)^n)^((d:ℝ)⁻¹) ≤ (2:ℝ)^n := by
      apply rpow_le_self_of_one_le (one_le_pow₀ (by norm_num))
      exact inv_le_one_of_one_le₀ hd'
    rw [mul_rpow (by positivity) hfac.le] at hsmall
    apply (h n x hx).trans
    calc
      _ = ((n.factorial:ℝ)*q⁻¹^n)*(x⁻¹^n*exp (-(x^d)⁻¹/2)) := by
        rw [mul_pow,div_eq_mul_inv,mul_inv,inv_pow,inv_pow]; ring
      _ ≤ ((n.factorial:ℝ)*q⁻¹^n)*(((2:ℝ)^n)^((d:ℝ)⁻¹)*(n.factorial:ℝ)^((d:ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ ≤ ((n.factorial:ℝ)*q⁻¹^n)*((2:ℝ)^n*(n.factorial:ℝ)^((d:ℝ)⁻¹)) := by gcongr
      _ = _ := by rw [div_pow,rpow_add hfac,rpow_one]; rw [inv_pow]; ring
  · rw [flat_deriv_zero p n (le_of_not_gt hx),norm_zero]; positivity

end PredictiveMemory.BPhysical.Gevrey
