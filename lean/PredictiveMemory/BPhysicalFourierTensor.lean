import PredictiveMemory.BPhysicalGevreyFourier
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Prod

/-! The actual complex Fourier coefficients on the square and their two
one-dimensional marginal estimates. Each argument is evaluated on the fixed
unit interval before pulling back to physical address coordinates. -/
noncomputable section
open Set Real MeasureTheory AddCircle
open scoped Topology
set_option maxHeartbeats 850000
namespace PredictiveMemory.BPhysical.Gevrey

def wave (k : ℤ) (x : ℝ) : ℂ := fourier k (x : AddCircle (1:ℝ))
theorem wave_norm (k : ℤ) (x : ℝ) : ‖wave k x‖ = 1 := Circle.norm_coe _
theorem wave_continuous (k : ℤ) : Continuous (wave k) :=
  (fourier k).continuous.comp (AddCircle.continuous_mk' _)
theorem wave_formula (k : ℤ) (x : ℝ) : wave k x = Complex.exp (2*Real.pi*Complex.I*k*x) := by
  simp [wave]

def complexCoeff (f : ℝ → ℂ) (k : ℤ) := ∫ x in (0:ℝ)..1, wave (-k) x * f x

theorem complexCoeff_eq (f : ℝ → ℂ) (k : ℤ) : complexCoeff f k = fourierCoeffOn zero_lt_one f k := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero,div_one,one_smul,smul_eq_mul,complexCoeff,wave]
  simp only [fourier_coe_apply,sub_zero]

theorem norm_complexCoeff {f : ℝ → ℂ} (k : ℤ) {H : ℝ} (h : ∀ x ∈ Icc 0 1, ‖f x‖ ≤ H) :
    ‖complexCoeff f k‖ ≤ H := by
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=H) (f:=fun x => wave (-k) x*f x) _).trans_eq (by norm_num)
  intro x hx; rw [norm_mul,wave_norm,one_mul]
  exact h x (Ioc_subset_Icc_self (by simpa only [uIoc_of_le zero_le_one] using hx))

theorem reconstruct {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) (hend : f 0 = f 1)
    (hs : Summable (complexCoeff f)) {x : ℝ} (hx : x ∈ Ioc 0 1) :
    HasSum (fun k : ℤ => complexCoeff f k * wave k x) (f x) := by
  let F : C(AddCircle (1:ℝ),ℂ) := ⟨liftIoc 1 0 f,liftIoc_zero_continuous hend hf⟩
  have he (k : ℤ) : fourierCoeff F k = complexCoeff f k := by
    rw [complexCoeff_eq]
    simpa only [F,ContinuousMap.coe_mk,zero_add] using fourierCoeff_liftIoc_eq (T:=(1:ℝ)) (a:=0) f k
  have hss : Summable (fourierCoeff F) := hs.congr fun k => (he k).symm
  have h := has_pointwise_sum_fourier_series_of_summable hss (x:AddCircle (1:ℝ))
  change HasSum _ (liftIoc 1 0 f (x:AddCircle (1:ℝ))) at h
  rw [liftIoc_coe_apply (by simpa only [zero_add] using hx)] at h
  simpa only [he,smul_eq_mul,wave] using h

theorem stretched_summable {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    Summable (fun i : ℤ => exp (-c*|(i:ℝ)|^β)) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/β)
  have hh : 1 < β*(m:ℝ) := by linarith [(div_lt_iff₀ hβ).mp hm]
  let q : ℤ → ℝ := fun i => if i=0 then 1 else 0
  have hq : Summable q := by
    apply summable_of_ne_finset_zero (s:={0})
    intro i hi; simp_all [q]
  let A := (m.factorial:ℝ)/c^m
  have hp := ((Real.summable_abs_int_rpow hh).mul_left A).add hq
  apply hp.of_nonneg_of_le (fun i => (exp_pos _).le)
  intro i
  by_cases hi : i=0
  · subst i; simp [q,zero_rpow hβ.ne',zero_rpow (show -(β*(m:ℝ))≠0 by linarith)]
  have hx : 0 < |(i:ℝ)| := abs_pos.mpr (by exact_mod_cast hi)
  let X := |(i:ℝ)|^β
  have hX : 0 < X := rpow_pos_of_pos hx _
  have hmass := (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos m : 0 < (m.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp (c*X) (mul_pos hc hX).le m)
  simp only [q,if_neg hi,add_zero]
  rw [show -c*|(i:ℝ)|^β = -(c*X) by dsimp [X]; ring,exp_neg,rpow_neg hx.le,
    Real.rpow_mul_natCast hx.le,← div_eq_mul_inv]
  change _ ≤ ((m.factorial:ℝ)/c^m)/X^m
  rw [div_div,le_div_iff₀ (mul_pos (pow_pos hc _) (pow_pos hX _)),inv_mul_eq_div,
    div_le_iff₀ (exp_pos _),← mul_pow,mul_comm (m.factorial:ℝ)]
  exact hmass

def doubleCoeff (f : ℝ → ℝ → ℂ) (k : ℤ × ℤ) :=
  complexCoeff (fun x => complexCoeff (f x) k.2) k.1

theorem complexCoeff_continuous {f : ℝ → ℝ → ℂ} (hf : Continuous f.uncurry) (k : ℤ) :
    Continuous (fun x => complexCoeff (f x) k) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact ((wave_continuous _).comp continuous_snd).mul hf

theorem coeff_swap {f : ℝ → ℝ → ℂ} (hf : Continuous f.uncurry) (k : ℤ × ℤ) :
    doubleCoeff f k = doubleCoeff (fun y x => f x y) k.swap := by
  let F := fun x y => wave (-k.1) x * (wave (-k.2) y * f x y)
  have hC : Continuous F.uncurry := ((wave_continuous _).comp continuous_fst).mul (((wave_continuous _).comp continuous_snd).mul hf)
  have hfi : Integrable F.uncurry ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 1))) := by
    rw [Measure.prod_restrict]
    exact (hC.continuousOn.integrableOn_compact ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  unfold doubleCoeff complexCoeff
  simp_rw [←intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le zero_le_one]
  calc
    _ = ∫ y in Ioc (0:ℝ) 1, ∫ x in Ioc (0:ℝ) 1, F x y := MeasureTheory.integral_integral_swap hfi
    _ = _ := by
      apply integral_congr_ae; filter_upwards with y
      apply integral_congr_ae; filter_upwards with x
      dsimp [F]; ring

theorem reconstruct_square {f : ℝ → ℝ → ℂ} (hf : Continuous f.uncurry)
    (h₁ : ∀ y, f 0 y = f 1 y) (h₂ : ∀ x, f x 0 = f x 1)
    (hrow : ∀ x ∈ Ioc 0 1, Summable (complexCoeff (f x)))
    (hs : Summable (fun k : ℤ × ℤ => ‖doubleCoeff f k‖)) {x y : ℝ} (hx : x ∈ Ioc 0 1) (hy : y ∈ Ioc 0 1) :
    HasSum (fun k : ℤ×ℤ => doubleCoeff f k * wave k.1 x * wave k.2 y) (f x y) := by
  let F := fun k : ℤ×ℤ => doubleCoeff f k * wave k.1 x * wave k.2 y
  have hsF : Summable F := (hs.congr fun k => (by simp [F,wave_norm] : ‖doubleCoeff f k‖ = ‖F k‖)).of_norm
  have hfib (j : ℤ) : HasSum (fun i : ℤ => F (i,j)) (complexCoeff (f x) j * wave j y) := by
    have hslice := hs.of_norm.prod_symm.prod_factor (b:=j)
    have h := reconstruct (complexCoeff_continuous hf j).continuousOn (by simp_rw [show f 0=f 1 from funext h₁]) hslice hx
    exact h.mul_right (wave j y)
  have hrec := reconstruct (hf.comp (continuous_const.prodMk continuous_id)).continuousOn (h₂ x) (hrow x hx) hy
  have hswap := (Equiv.prodComm ℤ ℤ).hasSum_iff.mpr hsF.hasSum
  have he := (hswap.prod_fiberwise hfib).unique hrec
  change (∑' k, F k) = f x y at he
  change HasSum F (f x y)
  rw [←he]; exact hsF.hasSum

end PredictiveMemory.BPhysical.Gevrey
