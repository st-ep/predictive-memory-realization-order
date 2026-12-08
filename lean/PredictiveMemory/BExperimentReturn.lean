import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic

/-! The finite power-sum computation in the return detector. Zero-weight
crossings may be added to reach its fixed capacity. -/

noncomputable section
open Finset Polynomial

namespace PredictiveMemory.CubicExperiment

/-- Coefficients of the truncated exponential of the negative power sums,
computed by Newton's recurrence. Only moments 1 through k enter coefficient k. -/
def returnCoeff (moment : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else
    -(∑ j : Fin k, returnCoeff moment j.val * moment (k-j.val)) / k
termination_by k

def returnTest (K : ℕ) (moment : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (K+1), returnCoeff moment j

private theorem returnCoeff_powerSum {K : ℕ} (y : Fin K → ℝ) (k : ℕ) :
    returnCoeff (fun p => ∑ i, y i ^ p) k =
      (-1 : ℝ) ^ k * MvPolynomial.aeval y (MvPolynomial.esymm (Fin K) ℝ k) := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · simp [returnCoeff, hk, MvPolynomial.esymm_zero]
    have h := congrArg (MvPolynomial.aeval y)
      (MvPolynomial.mul_esymm_eq_sum (Fin K) ℝ k)
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
      MvPolynomial.psum, MvPolynomial.aeval_X] at h
    rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ] at h
    simp only [lt_self_iff_false, if_false, add_zero] at h
    have hs : (∑ x ∈ range k, if x < k then
        (-1 : ℝ)^x * MvPolynomial.aeval y (MvPolynomial.esymm (Fin K) ℝ x) *
          (∑ i, y i ^ (k-x)) else 0) =
      ∑ j : Fin k, returnCoeff (fun p => ∑ i, y i ^ p) j.val *
        (∑ i, y i ^ (k-j.val)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      rw [if_pos j.isLt, ih _ j.isLt]
    rw [hs] at h
    rw [returnCoeff, if_neg hk]
    apply (div_eq_iff (by exact_mod_cast hk : (k : ℝ) ≠ 0)).2
    have sign := congrArg (fun x : ℝ => (-1 : ℝ)^k * x) h
    simp only [pow_succ] at sign
    rw [show (-1 : ℝ)^k * ((-1)^k * -1 * _) =
        (((-1 : ℝ)^k * (-1)^k) * -1) * _ by ring,
      ← mul_pow] at sign
    simpa [mul_assoc, mul_comm, mul_left_comm] using sign.symm

/-- For the power sums of crossing heights, the detector is
exactly the product of the factors 1-y; the zeroth moment is irrelevant. -/
theorem returnTest_powerSum {K : ℕ} (y : Fin K → ℝ) :
    returnTest K (fun p => ∑ i, y i ^ p) = ∏ i, (1-y i) := by
  classical
  let ys := (Finset.univ : Finset (Fin K)).val.map y
  have h := congrArg (Polynomial.eval 1) (Multiset.prod_X_sub_X_eq_sum_esymm ys)
  simp only [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
    Polynomial.eval_sub, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X,
    one_pow, mul_one] at h
  simpa [returnTest, returnCoeff_powerSum, MvPolynomial.aeval_esymm_eq_multiset_esymm,
    ys, Finset.prod_eq_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map,
    Function.comp_def] using h.symm

theorem returnTest_compulsory_crossing {K : ℕ} (y : Fin K → ℝ) (i : Fin K) (hi : y i = 1) :
    returnTest K (fun p => ∑ i, y i ^ p) = 0 := by
  rw [returnTest_powerSum]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem returnTest_empty (K : ℕ) : returnTest K (fun _ => 0) = 1 := by
  have hc (k : ℕ) : returnCoeff (fun _ => 0) k = if k = 0 then 1 else 0 := by
    rw [returnCoeff]
    split <;> simp
  simp [returnTest, hc]

/-- Reading a span uses only positive moments through the capacity, never
the number of zero-height crossings. -/
theorem returnCoeff_congr {a b : ℕ → ℝ} (k : ℕ)
    (h : ∀ j, 0 < j → j ≤ k → a j = b j) : returnCoeff a k = returnCoeff b k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [returnCoeff, returnCoeff]
    split
    · rfl
    · congr 2
      apply Finset.sum_congr rfl
      intro j _
      rw [ih j.val j.isLt (fun i hi hij => h i hi (hij.trans j.isLt.le)),
        h (k-j.val) (Nat.sub_pos_of_lt j.isLt) (Nat.sub_le ..)]

theorem returnTest_from_crossings {K : ℕ} (y : Fin K → ℝ) (a : ℕ → ℝ)
    (h : ∀ j, 0 < j → j ≤ K → a j = ∑ i, y i ^ j) :
    returnTest K a = ∏ i, (1-y i) := by
  rw [← returnTest_powerSum, returnTest, returnTest]
  apply Finset.sum_congr rfl
  intro j hj
  exact returnCoeff_congr _ (fun i hi hij => h i hi (hij.trans (Nat.le_of_lt_succ (mem_range.mp hj))))

/-- Off localized spans the moments may have either sign. The division by
the degree in Newton's recurrence cancels the number of summands. -/
theorem abs_returnCoeff_le {M : ℝ} (hM : 1 ≤ M) (a : ℕ → ℝ) (k : ℕ)
    (ha : ∀ j, 0 < j → j ≤ k → |a j| ≤ M) :
    |returnCoeff a k| ≤ M ^ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hM' := zero_le_one.trans hM
    by_cases hk : k = 0
    · simp [hk, returnCoeff]
    have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    rw [returnCoeff, if_neg hk, abs_div, abs_neg, abs_of_pos hk', div_le_iff₀ hk']
    apply (Finset.abs_sum_le_sum_abs ..).trans
    have hh : ∀ j : Fin k, |returnCoeff a j * a (k-j)| ≤ M^k := by
      intro j
      rw [abs_mul]
      calc
        _ ≤ M^j.val * M := mul_le_mul
          (ih j.val j.isLt (fun i hi hij => ha i hi (hij.trans j.isLt.le)))
          (ha (k-j) (Nat.sub_pos_of_lt j.isLt) (Nat.sub_le ..)) (abs_nonneg _) (pow_nonneg hM' _)
        _ = M^(j.val+1) := (pow_succ ..).symm
        _ ≤ M^k := pow_le_pow_right₀ hM j.isLt
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hh j)

theorem abs_returnTest_le {M : ℝ} (hM : 1 ≤ M) (a : ℕ → ℝ) (K : ℕ)
    (ha : ∀ j, 0 < j → j ≤ K → |a j| ≤ M) :
    |returnTest K a| ≤ (K+1 : ℝ) * M^K := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have bound (j : ℕ) (hj : j ∈ range (K+1)) : |returnCoeff a j| ≤ M^K := by
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    exact (abs_returnCoeff_le hM a j (fun i hi hij => ha i hi (hij.trans hj'))).trans
      (pow_le_pow_right₀ hM hj')
  simpa using Finset.sum_le_sum bound

end PredictiveMemory.CubicExperiment
