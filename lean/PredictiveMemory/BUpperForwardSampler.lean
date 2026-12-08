import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-! Real forward samples of a polynomial endpoint derivative. One set of
Chebyshev extrema simultaneously supports all polynomials of the given
degree. Positivity of the elementary symmetric factors at the endpoint
gives the required degree-squared cost per derivative. -/
noncomputable section
open Finset Polynomial Polynomial.Chebyshev
open scoped Polynomial
namespace PredictiveMemory.Cubic

private def endpointWeight (d k i : ℕ) : ℝ :=
  let s := Finset.range (d+1)
  k.factorial * (∑ t ∈ (s.erase i).powersetCard (s.card-(k+1)), ∏ j ∈ t, (1-node d j))
    / (∏ j ∈ s.erase i, (node d i-node d j))

private theorem endpoint_formula (d k : ℕ) (hk : k ≤ d) (P : ℝ[X]) (hP : P.degree ≤ d) :
    (derivative^[k] P).eval 1 = ∑ i ∈ range (d+1), P.eval (node d i) * endpointWeight d k i := by
  let s := Finset.range (d+1)
  have h := Lagrange.eval_iterate_derivative_eq_sum (strictAntiOn_node d).injOn
    (P:=P) (hP.trans_lt (by rw [Finset.card_range]; exact_mod_cast Nat.lt_succ_self d)) (k:=k) (by simpa using hk) (1:ℝ)
  rw [h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp [endpointWeight]
  ring

private theorem endpoint_weight_sign (d k i : ℕ) (hi : i ≤ d) :
    0 ≤ (-1:ℝ)^i * endpointWeight d k i := by
  let s := Finset.range (d+1)
  let num := ∑ t ∈ (s.erase i).powersetCard (s.card-(k+1)), ∏ j ∈ t, (1-node d j)
  let den := ∏ j ∈ s.erase i, (node d i-node d j)
  have hn : 0 ≤ num := Finset.sum_nonneg fun t _ =>
    Finset.prod_nonneg (fun j _ => sub_nonneg.mpr node_mem_Icc.2)
  have hd : 0 < (-1:ℝ)^i*den := zero_lt_prod_node_sub_node hi
  change 0 ≤ (-1:ℝ)^i*((k.factorial:ℝ)*num/den)
  have hsign : (-1:ℝ)^i / den = ((-1:ℝ)^i*den)⁻¹ := by rw [mul_inv_rev,← inv_pow,inv_neg,inv_one,div_eq_mul_inv,mul_comm]
  rw [show (-1:ℝ)^i*((k.factorial:ℝ)*num/den) = ((-1:ℝ)^i/den)*((k.factorial:ℝ)*num) by ring,hsign]
  exact mul_nonneg (inv_nonneg.mpr hd.le) (mul_nonneg (Nat.cast_nonneg _) hn)

private theorem chebyshev_endpoint_bound {k d : ℕ} (hk : k ≤ d) :
    (derivative^[k] (T ℝ d)).eval 1 ≤ ((d:ℝ)^2)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkd : k ≤ d := (Nat.le_succ _).trans hk
    have H := iterate_derivative_T_eval_one_recurrence (R:=ℝ) (d:ℤ) k
    push_cast at H
    let A := (derivative^[k+1] (T ℝ d)).eval 1
    let B := (derivative^[k] (T ℝ d)).eval 1
    change (2*(k:ℝ)+1)*A = ((d:ℝ)^2-k^2)*B at H
    have hK : (0:ℝ) ≤ d^2-(k:ℝ)^2 := sub_nonneg.mpr (by gcongr)
    have hr := mul_le_mul_of_nonneg_left (ih hkd) hK
    have hD : 0 ≤ ((d:ℝ)^2)^k := by positivity
    have hu := mul_le_mul_of_nonneg_right (sub_le_self ((d:ℝ)^2) (sq_nonneg (k:ℝ))) hD
    have hle : (2*(k:ℝ)+1)*A ≤ ((d:ℝ)^2)^k*d^2 := H.le.trans ((hr.trans hu).trans_eq (mul_comm ..))
    change A ≤ _
    rw [pow_succ]
    by_cases hA : 0 ≤ A
    · exact (le_mul_of_one_le_left hA (by linarith [Nat.cast_nonneg (α:=ℝ) k] : (1:ℝ) ≤ 2*k+1)).trans hle
    · exact (le_of_not_ge hA).trans (by positivity)

/-- At the right endpoint the derivative weights have total variation at
most degree^(2k), with the same sample locations for every polynomial. -/
theorem endpoint_polynomial_sampler (d k : ℕ) (hk : k ≤ d) :
    ∃ weight : ℕ → ℝ, (∑ i ∈ range (d+1), |weight i|) ≤ ((d:ℝ)^2)^k ∧
    ∀ P : ℝ[X], P.degree ≤ d →
      (derivative^[k] P).eval 1 = ∑ i ∈ range (d+1), P.eval (node d i)*weight i := by
  refine ⟨endpointWeight d k,?_,endpoint_formula d k hk⟩
  have h := endpoint_formula d k hk (T ℝ d) (by simp [degree_T])
  have he : ∀ i ∈ range (d+1), |endpointWeight d k i| = (T ℝ d).eval (node d i)*endpointWeight d k i := by
    intro i hi
    have hid : i ≤ d := Finset.mem_range_succ_iff.mp hi
    rw [eval_T_real_node (Finset.mem_Iic.mpr hid),←abs_of_nonneg (endpoint_weight_sign d k i hid),abs_mul,abs_neg_one_pow,one_mul]
  exact (Finset.sum_congr rfl he).le.trans (h.symm.le.trans (chebyshev_endpoint_bound hk))


/-- Forward times in [0,1/2] and signed coefficients which extract the
k-th Taylor derivative exactly on every monomial through degree d. -/
theorem forward_monomial_sampler (d k : ℕ) (hk : k ≤ d) :
    ∃ (t w : ℕ → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) (1/2)) ∧
      (∑ i ∈ range (d+1), |w i|) ≤ (4*(d:ℝ)^2)^k ∧
      ∀ j ≤ d, (∑ i ∈ range (d+1), (t i)^j * w i) = if j=k then k.factorial else 0 := by
  obtain ⟨v,hv,hpoly⟩ := endpoint_polynomial_sampler d k hk
  let t := fun i => (node d i-1)*(-1/4)
  let w := fun i => (-4:ℝ)^k*v i
  refine ⟨t,w,fun i => ?_,?_,?_⟩
  · obtain ⟨hl,hu⟩ := node_mem_Icc (n:=d) (i:=i)
    dsimp only [t]
    constructor <;> linarith
  · simp only [w,abs_mul,abs_pow,show |(-4:ℝ)|=4 by norm_num,← Finset.mul_sum,mul_pow]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  · intro j hj
    let P := (X-C (1:ℝ))^j
    have hdeg : P.degree = j := by dsimp only [P]; rw [degree_pow,degree_X_sub_C]; simp
    have H := hpoly P (hdeg.trans_le (by exact_mod_cast hj))
    have heval (i : ℕ) : P.eval (node d i) = (node d i-1)^j := by simp [P]
    have e : (∑ i ∈ range (d+1), (t i)^j * w i) = (((-1/4:ℝ)^j)*(-4)^k)*(derivative^[k] P).eval 1 := by
      rw [H,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [heval]
      dsimp only [t,w]
      rw [mul_pow]
      ring
    rw [e]
    rcases lt_trichotomy j k with h|rfl|h
    · rw [iterate_derivative_eq_zero_of_degree_lt (hdeg.trans_lt (by exact_mod_cast h))]
      simp [h.ne]
    · simp only [P,iterate_derivative_X_sub_pow_self,eval_natCast,←mul_pow]
      norm_num
    · simp only [if_neg h.ne',P,iterate_derivative_X_sub_pow,nsmul_eq_mul,eval_mul,eval_natCast,
        eval_pow,eval_sub,eval_X,eval_C,sub_self,zero_pow (Nat.sub_ne_zero_of_lt h),mul_zero,Nat.cast_zero]

end PredictiveMemory.Cubic
