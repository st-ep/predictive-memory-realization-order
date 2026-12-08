import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Choose.Bounds

/-! Real-node sampling of a linear combination of Taylor coefficients.
The nodes in the interpolation polynomial are equally spaced. The product
of their separations gives an exponential bound in the degree. -/

noncomputable section
open Polynomial Finset Real
namespace PredictiveMemory.BPhysical.CoefficientSampling

private def sep (i j : ℕ) : ℝ := if i = j then 1 else |(i:ℝ)-j|

private theorem sep_product (d i : ℕ) (hi : i ≤ d) :
    (∏ j ∈ range (d+1), sep i j) = (i.factorial:ℝ) * (d-i).factorial := by
  induction d with
  | zero => simp [show i = 0 by omega,sep]
  | succ d ih =>
    rw [prod_range_succ]
    by_cases hh : i = d+1
    · subst i
      rw [show sep (d+1) (d+1) = 1 by simp [sep],mul_one]
      simp only [Nat.sub_self,Nat.factorial_zero,Nat.cast_one,mul_one]
      rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range,Nat.cast_prod]
      apply prod_congr rfl
      intro j hj
      have hj' : j < d+1 := mem_range.mp hj
      rw [sep,if_neg (by omega),Nat.cast_sub hj'.le,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hj'.le))]
    · have hid : i ≤ d := by omega
      rw [ih hid,sep,if_neg hh,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hid.trans (Nat.le_succ d))),
        show d+1-i = (d-i)+1 by omega,Nat.factorial_succ]
      push_cast [Nat.cast_sub hid]
      ring

def node (d i : ℕ) : ℝ := i/d

private theorem inverse_spacings {d i : ℕ} (hd : 1 ≤ d) (hi : i ≤ d) :
    ∏ j ∈ (range (d+1)).erase i, |(node d i - node d j)⁻¹| ≤ (2*exp 1)^d := by
  have hdp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have himem : i ∈ range (d+1) := mem_range.mpr (by omega)
  have hsep : (∏ j ∈ (range (d+1)).erase i, sep i j) =
      (i.factorial:ℝ) * (d-i).factorial := by
    have h := mul_prod_erase (range (d+1)) (sep i) himem
    rw [show sep i i = 1 by simp [sep],one_mul,sep_product d i hi] at h
    exact h
  have heq (j : ℕ) (hj : j ∈ (range (d+1)).erase i) :
      |(node d i-node d j)⁻¹| = (d:ℝ) / sep i j := by
    rw [node,node,← sub_div,abs_inv,abs_div,abs_of_pos hdp,inv_div,sep,if_neg (mem_erase.mp hj).1.symm]
  rw [prod_congr rfl heq,prod_div_distrib,prod_const,card_erase_of_mem himem,card_range,hsep]
  simp only [Nat.add_sub_cancel]
  have hchoose : (d.choose i:ℝ) * i.factorial * (d-i).factorial = d.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hfac : (i.factorial:ℝ) ≠ 0 := by positivity
  have hfac' : ((d-i).factorial:ℝ) ≠ 0 := by positivity
  have hfacd : (d.factorial:ℝ) ≠ 0 := by positivity
  calc
    _ = (d.choose i:ℝ) * ((d:ℝ)^d / d.factorial) := by
      field_simp
      nlinarith only [hchoose]
    _ ≤ (2:ℝ)^d * exp d := mul_le_mul (by exact_mod_cast Nat.choose_le_two_pow d i)
      (pow_div_factorial_le_exp d hdp.le d) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow,← Real.exp_nat_mul]; simp

private theorem product_coeff_bound {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (hv : ∀ i ∈ s, |v i| ≤ 1) (k : ℕ) :
    |(∏ i ∈ s, (X - C (v i))).coeff k| ≤ (2:ℝ)^s.card := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp [coeff_one]; split <;> norm_num
  | @insert i s hi ih =>
    have hvs (j : ι) (hj : j ∈ s) := hv j (mem_insert_of_mem hj)
    have hvi := hv i (mem_insert_self i s)
    set P := ∏ j ∈ s, (X-C (v j))
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ,mul_comm _ P,mul_sub,coeff_sub,coeff_mul_C]
    have hX : |(P*X).coeff k| ≤ (2:ℝ)^s.card := by
      cases k with
      | zero => simp
      | succ k => rw [coeff_mul_X]; exact ih hvs k
    apply (abs_sub ..).trans
    rw [abs_mul]
    have h := mul_le_mul (ih hvs k) hvi (abs_nonneg _) (by positivity)
    linarith

/-- Every individual monomial coefficient of every cardinal interpolating
polynomial is bounded by a fixed exponential in the degree. -/
theorem basis_coeff {d i : ℕ} (hd : 1 ≤ d) (hi : i ≤ d) (k : ℕ) :
    |(Lagrange.basis (range (d+1)) (node d) i).coeff k| ≤ (4*exp 1)^d := by
  classical
  let S := (range (d+1)).erase i
  have hc : S.card = d := by simp [S,card_erase_of_mem (mem_range.mpr (show i < d+1 by omega))]
  have hdp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hn (j : ℕ) (hj : j ∈ S) : |node d j| ≤ 1 := by
    rw [node, abs_of_nonneg (by positivity),div_le_one hdp]
    exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp (mem_erase.mp hj).2)
  have hb := product_coeff_bound S (node d) hn k
  rw [hc] at hb
  simp only [Lagrange.basis,Lagrange.basisDivisor,Finset.prod_mul_distrib,← map_prod,coeff_C_mul,
    abs_mul,Finset.abs_prod]
  calc
    _ ≤ (2*exp 1)^d * (2:ℝ)^d := mul_le_mul (inverse_spacings hd hi) hb (abs_nonneg _) (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; ring

def weight (d D : ℕ) (h : ℝ) (a : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range (D+1), a j * h⁻¹^j * (Lagrange.basis (range (d+1)) (node d) i).coeff j

/-- The Taylor functional is exactly reproduced on every monomial through
degree `d`, including monomials beyond the prescribed cutoff `D`. -/
theorem moment {d D : ℕ} (hd : 1 ≤ d) {h : ℝ} (hh : 0 < h) (a : ℕ → ℝ)
    {k : ℕ} (hk : k ≤ d) :
    ∑ i ∈ range (d+1), weight d D h a i * (h*node d i)^k =
      if k ≤ D then a k else 0 := by
  have hdn : (d:ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hinj : Set.InjOn (node d) (range (d+1) : Set ℕ) := by
    intro i _ j _ hij
    unfold node at hij
    exact_mod_cast (div_left_inj' hdn).mp hij
  have hdeg : (X^k : ℝ[X]).degree < ((range (d+1)).card:ℕ) := by
    rw [Polynomial.degree_X_pow,card_range]
    exact WithBot.coe_lt_coe.mpr (by omega : k < d+1)
  have hrep (j : ℕ) := congrArg (fun P : ℝ[X] => P.coeff j) (Lagrange.eq_interpolate hinj hdeg)
  simp only [Lagrange.interpolate_apply,finset_sum_coeff,coeff_C_mul,eval_pow,eval_X] at hrep
  unfold weight
  simp only [sum_mul,mul_pow]
  rw [sum_comm]
  calc
    _ = ∑ j ∈ range (D+1), (a j*h⁻¹^j*h^k) * (X^k : ℝ[X]).coeff j := by
      apply sum_congr rfl
      intro j _
      rw [hrep j,mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [coeff_X_pow]
      by_cases hkD : k ≤ D
      · simp [hkD,mem_range,hh.ne']
      · simp [hkD,mem_range]

theorem mass_bound {d D : ℕ} (hd : 1 ≤ d) (hDd : D ≤ d) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1)
    (a : ℕ → ℝ) (ha : ∀ j ≤ D, |a j| ≤ 1) :
    ∑ i ∈ range (d+1), |weight d D h a i| ≤ (16 * exp 1)^d * h⁻¹^D := by
  have hi : 1 ≤ h⁻¹ := (one_le_inv₀ hh).mpr hh'
  have hcard (k : ℕ) : (k:ℝ)+1 ≤ 2^k := by
    exact_mod_cast Nat.lt_two_pow_self (n:=k)
  have hweight (i : ℕ) (hi' : i ∈ range (d+1)) :
      |weight d D h a i| ≤ ((D:ℝ)+1)*(h⁻¹^D*(4*exp 1)^d) := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ j ∈ range (D+1), (1*h⁻¹^D)*(4*exp 1)^d := by
        apply sum_le_sum
        intro j hj
        have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
        rw [abs_mul,abs_mul,abs_pow,abs_of_pos (inv_pos.mpr hh)]
        gcongr
        · exact ha j hj'
        · exact hi
        · exact basis_coeff hd (Nat.lt_succ_iff.mp (mem_range.mp hi')) j
      _ = _ := by simp
  calc
    _ ≤ ∑ _i ∈ range (d+1), ((D:ℝ)+1)*(h⁻¹^D*(4*exp 1)^d) := sum_le_sum hweight
    _ = (((d:ℝ)+1)*((D:ℝ)+1)) * (h⁻¹^D*(4*exp 1)^d) := by simp; ring
    _ ≤ ((2:ℝ)^d*2^d)*(h⁻¹^D*(4*exp 1)^d) := by
      gcongr
      · exact hcard d
      · exact (hcard D).trans (pow_le_pow_right₀ (by norm_num) hDd)
    _ = _ := by
      rw [show (16:ℝ)*exp 1 = 2*2*(4*exp 1) by ring, mul_pow (2*2:ℝ) (4*exp 1),mul_pow (2:ℝ) 2]
      ring

/-- Recover a weighted sum of the first coefficients from nodal evaluations.
The hypothesis is a bound on the discarded Taylor tail at the sampled points. -/
theorem functional_error {d D : ℕ} (hd : 1 ≤ d) (hDd : D ≤ d) {h E : ℝ}
    (hh : 0 < h) (hh' : h ≤ 1) (hE : 0 ≤ E) (a : ℕ → ℝ)
    (ha : ∀ j ≤ D, |a j| ≤ 1) (f : ℂ → ℂ) (c : ℕ → ℂ)
    (ht : ∀ i ∈ range (d+1), ‖f (h*node d i) -
      ∑ k ∈ range (d+1), c k*((h*node d i:ℝ):ℂ)^k‖ ≤ E) :
    ‖(∑ i ∈ range (d+1), (weight d D h a i:ℂ)*f (h*node d i)) -
      ∑ k ∈ range (D+1), (a k:ℂ)*c k‖ ≤ (16*exp 1)^d*h⁻¹^D*E := by
  let P := fun i : ℕ => ∑ k ∈ range (d+1), c k*((h*node d i:ℝ):ℂ)^k
  have hm (k : ℕ) (hk : k ∈ range (d+1)) :
      (∑ i ∈ range (d+1), (weight d D h a i:ℂ)*((h*node d i:ℝ):ℂ)^k) =
          if k ≤ D then (a k:ℂ) else 0 := by
    have hr := moment (D:=D) hd hh a (Nat.lt_succ_iff.mp (mem_range.mp hk))
    by_cases hkd : k ≤ D <;> simp only [hkd,if_true,if_false] at hr ⊢ <;> exact_mod_cast hr
  have heq : (∑ i ∈ range (d+1), (weight d D h a i:ℂ)*P i) = ∑ k ∈ range (D+1), (a k:ℂ)*c k := by
    simp only [P,mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ k ∈ range (d+1), (if k ≤ D then (a k:ℂ) else 0)*c k := by
        apply sum_congr rfl
        intro k hk
        rw [← hm k hk,sum_mul]
        apply sum_congr rfl; intro j _; ring
      _ = ∑ k ∈ range (D+1), (a k:ℂ)*c k := by
        rw [← sum_subset (range_mono (Nat.succ_le_succ hDd)) (f := fun k =>
          (if k ≤ D then (a k:ℂ) else 0)*c k) (by intro i _ hi; simp [mem_range] at hi; simp [hi])]
        apply sum_congr rfl; intro j hj
        simp [Nat.lt_succ_iff.mp (mem_range.mp hj)]
  rw [← heq,← sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ i ∈ range (d+1), |weight d D h a i| * E := by
      apply sum_le_sum
      intro i hi
      rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (ht i hi) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (mass_bound hd hDd hh hh' a ha) hE

def taylorCoeff (f : ℂ → ℂ) (k : ℕ) : ℂ := ((k.factorial:ℂ)⁻¹) * iteratedDeriv k f 0

/-- Remainder for the actual complex Taylor coefficients on the smaller
real sampling interval. -/
theorem taylor_error {r h U : ℝ} (hh : 0 ≤ h) (hhr : h < r) (hU : 0 ≤ U)
    {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (Metric.ball 0 r))
    (hb : ∀ z ∈ Metric.sphere (0:ℂ) r, ‖f z‖ ≤ U) {z : ℂ} (hz : ‖z‖ ≤ h) (n : ℕ) :
    ‖f z - ∑ k ∈ range n, taylorCoeff f k*z^k‖ ≤ U*(h/r)^n/(1-h/r) := by
  let P := fun n => ∑ k ∈ range n, taylorCoeff f k*z^k
  have hr : 0 < r := hh.trans_lt hhr
  have hs : HasSum (fun k => taylorCoeff f k*z^k) (f z) := by
    simpa [taylorCoeff,smul_eq_mul,mul_left_comm,mul_comm,mul_assoc] using
      Complex.hasSum_taylorSeries_on_ball hf.differentiableOn (mem_ball_zero_iff.mpr (hz.trans_lt hhr))
  have hstep (k : ℕ) : dist (P k) (P (k+1)) ≤ U*(h/r)^k := by
    simp only [P,sum_range_succ,dist_eq_norm,sub_add_cancel_left,norm_neg,norm_mul,norm_pow,
      taylorCoeff,norm_inv,Complex.norm_natCast]
    have hder := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr hf hb
    calc
      _ ≤ ((k.factorial:ℝ)⁻¹*((k.factorial:ℝ)*U/r^k)) * h^k := by gcongr
      _ = _ := by rw [div_pow]; field_simp
  have h := dist_le_of_le_geometric_of_tendsto (h/r) U ((div_lt_one hr).mpr hhr)
    hstep hs.tendsto_sum_nat n
  rwa [dist_comm,dist_eq_norm] at h

/-- Appendix H's real sampling estimate. The degree and weights are chosen
before the holomorphic function, so the rule can be used simultaneously
over all input histories. For fixed `r,h`, the log mass is linear in
`1 + D + log U + M`. -/
theorem exists_rule {r h U M : ℝ} (hr : 0 < r) (hh : 0 < h) (hh' : h ≤ 1)
    (hsmall : h/r ≤ 1/2) (hdecay : (16*exp 1)*(h/r) ≤ exp (-1))
    (hU : 1 ≤ U) (hM : 0 ≤ M) (D : ℕ) (a : ℕ → ℝ) (ha : ∀ j ≤ D, |a j| ≤ 1) :
    ∃ d : ℕ, D ≤ d ∧ (∀ i ∈ range (d+1), 0 ≤ h*node d i ∧ h*node d i ≤ h) ∧
      (∑ i ∈ range (d+1), |weight d D h a i|) ≤
        exp (((D:ℝ)+log U+M+D*log h⁻¹+2)*log (16*exp 1) + D*log h⁻¹) ∧
      ∀ f : ℂ → ℂ, DiffContOnCl ℂ f (Metric.ball 0 r) →
        (∀ z ∈ Metric.sphere (0:ℂ) r, ‖f z‖ ≤ U) →
        ‖(∑ i ∈ range (d+1), (weight d D h a i:ℂ)*f (h*node d i)) -
          ∑ k ∈ range (D+1), (a k:ℂ)*taylorCoeff f k‖ ≤ exp (-M) := by
  let B := 16*exp 1
  let degreeCost := log U + M + D*log h⁻¹
  let d := D + ⌈degreeCost⌉₊ + 1
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [Real.one_le_exp (by norm_num : (0:ℝ)≤1)]
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hUp : 0 < U := zero_lt_one.trans_le hU
  have hXp : 0 ≤ degreeCost := add_nonneg (add_nonneg (Real.log_nonneg hU) hM)
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) (Real.log_nonneg ((one_le_inv₀ hh).mpr hh')))
  have hDd : D ≤ d := by dsimp [d]; omega
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hflo : degreeCost ≤ (d:ℝ) := by dsimp [d]; push_cast; linarith [Nat.le_ceil degreeCost,Nat.cast_nonneg (α:=ℝ) D]
  have hfhi : (d:ℝ) ≤ (D:ℝ)+degreeCost+2 := by dsimp [d]; push_cast; linarith [Nat.ceil_lt_add_one hXp]
  have hdp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hnodes (i : ℕ) (hi : i ∈ range (d+1)) : 0 ≤ h*node d i ∧ h*node d i ≤ h := by
    dsimp [node]
    refine ⟨by positivity,mul_le_of_le_one_right hh.le ((div_le_one hdp).mpr ?_)⟩
    exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hpow (x : ℝ) (hxp : 0 < x) (k : ℕ) : x^k = exp (k*log x) := by rw [exp_nat_mul,exp_log hxp]
  refine ⟨d,hDd,hnodes,?_,?_⟩
  · apply (mass_bound hd hDd hh hh' a ha).trans
    rw [hpow _ hBp,hpow _ (inv_pos.mpr hh),← exp_add]
    apply exp_le_exp.mpr
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_right _ (log_nonneg hB)
    dsimp [degreeCost] at hfhi
    linarith
  · intro f hf hb
    have h0 : 0 ≤ h/r := div_nonneg hh.le hr.le
    have hlt : h < r := (div_lt_one hr).mp (by linarith)
    let E := U*(h/r)^(d+1)/(1-h/r)
    have hE : 0 ≤ E := div_nonneg (mul_nonneg hUp.le (pow_nonneg h0 _)) (by linarith)
    apply (functional_error hd hDd hh hh' hE a ha f (taylorCoeff f) ?_).trans
    · calc
        (16*exp 1)^d*h⁻¹^D*E ≤ B^d*h⁻¹^D*(U*(h/r)^d) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          dsimp [E]
          apply (div_le_iff₀ (by linarith : 0<1-h/r)).mpr
          rw [pow_succ]
          nlinarith only [mul_le_mul_of_nonneg_left (by linarith : h/r ≤ 1-h/r)
            (mul_nonneg hUp.le (pow_nonneg h0 d))]
        _ = (B*(h/r))^d * h⁻¹^D * U := by rw [mul_pow]; ring
        _ ≤ exp (-1)^d * h⁻¹^D * U := by gcongr
        _ = exp (-(d:ℝ) + D*log h⁻¹ + log U) := by rw [hpow _ (inv_pos.mpr hh),
          ← exp_nat_mul,exp_add,exp_add,exp_log hUp]; ring_nf
        _ ≤ _ := exp_le_exp.mpr (by dsimp [degreeCost] at hflo; linarith)
    · intro i hi
      rw [← Complex.ofReal_mul]
      apply taylor_error hh.le hlt hUp.le hf hb _ (d+1)
      simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hnodes i hi).1] using (hnodes i hi).2

end PredictiveMemory.BPhysical.CoefficientSampling
