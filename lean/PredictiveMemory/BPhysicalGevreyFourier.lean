import PredictiveMemory.BPhysicalGevreyStep
import Mathlib.Analysis.Fourier.AddCircle

/-! Fourier estimates for the actual unit-interval coefficients of a smooth
periodic real function. The choice of derivative order is uniform over a
family with a common Gevrey bound. -/
noncomputable section
open Set Real MeasureTheory AddCircle
namespace PredictiveMemory.BPhysical.Gevrey

def coefficient (f : ℝ → ℝ) (k : ℤ) : ℂ :=
  fourierCoeffOn (show (0:ℝ)<1 by norm_num) (fun x => (f x:ℂ)) k

theorem coefficient_bound {f : ℝ → ℝ} (k : ℤ) {H : ℝ} (hb : ∀ x ∈ Icc 0 1, ‖f x‖ ≤ H) :
    ‖coefficient f k‖ ≤ H := by
  rw [coefficient,fourierCoeffOn_eq_integral]
  simp only [sub_zero,div_one,one_smul]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=H) _).trans_eq (by norm_num)
  intro x hx
  rw [uIoc_of_le zero_le_one] at hx
  simpa only [norm_smul,fourier_apply,Circle.norm_coe,one_mul,Complex.norm_real] using hb x (Ioc_subset_Icc_self hx)

theorem periodic_deriv {f : ℝ → ℝ} (h : Function.Periodic f 1) (n : ℕ) :
    iteratedDeriv n f 1 = iteratedDeriv n f 0 := by
  have eq : (fun x : ℝ => f (x+1)) = f := funext h
  have h' := congrFun (congrArg (iteratedDeriv n) eq) 0
  simpa only [iteratedDeriv_comp_add_const,zero_add] using h'

theorem derivative_multiplier {f : ℝ → ℝ} (hf : ContDiff ℝ (↑(⊤:ℕ∞) : WithTop ℕ∞) f)
    (hper : ∀ m, iteratedDeriv m f 1 = iteratedDeriv m f 0) {k : ℤ} (hk : k ≠ 0) (j : ℕ) :
    |(k:ℝ)| *‖coefficient (iteratedDeriv j f) k‖ ≤ ‖coefficient (iteratedDeriv (j+1) f) k‖ := by
  have diff (a : ℕ) := hf.differentiable_iteratedDeriv a (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top a))
  have hder (x : ℝ) : HasDerivAt (fun t : ℝ => ((iteratedDeriv j f t:ℝ):ℂ)) ((iteratedDeriv (j+1) f x:ℝ):ℂ) x := by
    rw [iteratedDeriv_succ]; exact ((diff j x).hasDerivAt).ofReal_comp
  have h := fourierCoeffOn_of_hasDerivAt zero_lt_one hk (fun x _ => hder x)
    ((Complex.continuous_ofReal.comp (diff (j+1)).continuous).intervalIntegrable ..)
  simp only [hper j,sub_self,mul_zero,Complex.ofReal_one,Complex.ofReal_zero,sub_zero,one_mul,zero_sub] at h
  change |(k:ℝ)| *‖fourierCoeffOn _ _ k‖ ≤ _
  rw [h,norm_mul,norm_neg,norm_div,norm_one,norm_mul,norm_mul,norm_mul,norm_neg,Complex.norm_ofNat,
    Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos]
  have hkabs : 0 < |(k:ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
  have hkint : ‖(k:ℂ)‖ = |(k:ℝ)| := by rw [←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  rw [hkint]
  change _ ≤ ‖fourierCoeffOn _ _ k‖
  have he : |(k:ℝ)| *(1/(2*π*|(k:ℝ)|)) = 1/(2*π) := by field_simp
  rw [←mul_assoc,he]
  apply mul_le_of_le_one_left (norm_nonneg _)
  apply (div_le_one (by positivity)).mpr; linarith [Real.two_le_pi]

theorem by_parts {f : ℝ → ℝ} (hf : ContDiff ℝ (↑(⊤:ℕ∞) : WithTop ℕ∞) f) (hper : ∀ m, iteratedDeriv m f 1 = iteratedDeriv m f 0)
    {k : ℤ} (hk : k ≠ 0) (n : ℕ) :
    |(k:ℝ)|^n*‖coefficient f k‖ ≤ ‖coefficient (iteratedDeriv n f) k‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (abs_nonneg _)).trans (derivative_multiplier hf hper hk n)

/-- Numerical optimization after integrating by parts. -/
theorem optimize {A B σ r U : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hσ : 0 < σ) (hr : 0 < r)
    (h : ∀ n : ℕ, r^n*U ≤ A*B^n*(n.factorial:ℝ)^σ) :
    U ≤ 2*A*exp (-(log 2)*(r/(2*B))^(σ⁻¹)) := by
  let v := (r/(2*B))^(σ⁻¹)
  let m := ⌊v⌋₊
  have hv : 0 < v := Real.rpow_pos_of_pos (by positivity) _
  have hm : (m:ℝ) ≤ v := Nat.floor_le hv.le
  have hm' : v-1 ≤ (m:ℝ) := by linarith [Nat.lt_floor_add_one v]
  have hmr : (m:ℝ)^σ ≤ r/(2*B) := by
    exact (rpow_le_rpow (by positivity) hm hσ.le).trans_eq (by dsimp [v]; rw [←rpow_mul (by positivity),inv_mul_cancel₀ hσ.ne',rpow_one])
  have hfac : (m.factorial:ℝ)^σ ≤ ((m:ℝ)^σ)^m := by
    rw [rpow_pow_comm (by positivity)] 
    apply rpow_le_rpow (by positivity) _ hσ.le
    exact_mod_cast Nat.factorial_le_pow m
  have hbound : B*((m:ℝ)^σ) ≤ r*(1/2) := by
    have hh := (le_div_iff₀ (by positivity : 0<2*B)).mp hmr
    linarith
  have hU : U ≤ A*(1/2:ℝ)^m := by
    apply le_of_mul_le_mul_left _ (pow_pos hr m)
    calc
      _ ≤ A*B^m*(m.factorial:ℝ)^σ := h m
      _ ≤ A*B^m*((m:ℝ)^σ)^m := mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = A*(B*((m:ℝ)^σ))^m := by rw [mul_pow]; ring
      _ ≤ A*(r*(1/2))^m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbound _) hA
      _ = _ := by rw [mul_pow]; ring
  have hlog : 0 ≤ log 2 := (log_pos (by norm_num)).le
  have hpow : (1/2:ℝ)^m = exp (-(log 2)*(m:ℝ)) := by
    rw [neg_mul,mul_comm,exp_neg,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2),one_div,inv_pow]
  rw [hpow] at hU
  apply hU.trans
  have he := exp_le_exp.mpr (show -(log 2)*(m:ℝ) ≤ log 2+(-(log 2)*v) by nlinarith [mul_le_mul_of_nonneg_left hm' hlog])
  rw [exp_add,exp_log (by norm_num : (0:ℝ)<2)] at he
  simpa [mul_left_comm,mul_assoc,v] using mul_le_mul_of_nonneg_left he hA

theorem fourier_decay {f : ℝ → ℝ} (hf : ContDiff ℝ (↑(⊤:ℕ∞) : WithTop ℕ∞) f) (hper : ∀ m, iteratedDeriv m f 1 = iteratedDeriv m f 0)
    {A B σ : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hσ : 0 < σ)
    (hb : ∀ n, ∀ x ∈ Icc (0:ℝ) 1, ‖iteratedDeriv n f x‖ ≤ A*B^n*(n.factorial:ℝ)^σ)
    (k : ℤ) :
    ‖coefficient f k‖ ≤ 2*A*exp (-(log 2)*(|(k:ℝ)|/(2*B))^(σ⁻¹)) := by
  by_cases hk : k=0
  · subst k; simp only [Int.cast_zero,abs_zero,zero_div,zero_rpow (inv_ne_zero hσ.ne'),mul_zero,exp_zero,mul_one]
    exact (coefficient_bound 0 (fun x hx => by simpa using hb 0 x hx)).trans (by linarith)
  · apply optimize hA hB hσ (abs_pos.mpr (by exact_mod_cast hk))
    intro n
    exact (by_parts hf hper hk n).trans (coefficient_bound k (hb n))

end PredictiveMemory.BPhysical.Gevrey
