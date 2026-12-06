import PredictiveMemory.LowerFamilySelector
import Mathlib.Data.Finsupp.Multiset

/-! Resolve an equal-weight selector component by ordinary coordinate derivatives. -/

noncomputable section
open scoped BigOperators
open Finset MvPolynomial
namespace PredictiveMemory.LowerFamily

def offset {n k : ℕ} (b : Index n k) : Fin (n+1) →₀ ℕ := exponent b - Finsupp.single 0 1

private theorem single_le_exponent {n k : ℕ} (b : Index n k) : Finsupp.single 0 1 ≤ exponent b := by
  intro i; by_cases h : i=0
  · subst i; simpa [exponent] using b.property.2.2
  · simp [Ne.symm h]

private theorem offset_add {n k : ℕ} (b : Index n k) : offset b + Finsupp.single 0 1 = exponent b :=
  tsub_add_cancel_of_le (single_le_exponent b)

private theorem mass_add {n : ℕ} (a b : Fin (n+1) →₀ ℕ) : mass (a+b) = mass a + mass b := by
  simp [mass, Nat.mul_add, Finset.sum_add_distrib]

private theorem mass_first (n : ℕ) : mass (Finsupp.single (0 : Fin (n+1)) 1) = n+1 := by
  simp [mass, rateNum, Finsupp.single_apply, mul_ite]

private theorem atom_of_mass_one {n : ℕ} (d : Fin (n+1) →₀ ℕ) (h : mass d = n+1) :
    d = Finsupp.single 0 1 := by
  have htrans (i : Fin (n+1)) (hi : i ≠ 0) : d i = 0 := by
    by_contra! hd
    have hu := Finset.single_le_sum (f := fun j => rateNum j * d j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    change rateNum i * d i ≤ mass d at hu
    have hp : 1 ≤ d i := by omega
    have hrate : n+1 < rateNum i := by have hn : i.val ≠ 0 := fun e => hi (Fin.ext e); unfold rateNum; omega
    have hb := Nat.mul_le_mul_left (rateNum i) hp
    omega
  have hs : mass d = rateNum (0 : Fin (n+1)) * d 0 := by
    unfold mass; apply Finset.sum_eq_single 0
    · intro i _ hi; simp [htrans i hi]
    · simp
  have hd : d 0 = 1 := by simp [rateNum] at hs; nlinarith
  ext i; by_cases hi : i = 0
  · subst i; simpa using hd
  · simp [htrans i hi, Ne.symm hi]

/-- In a frequency class the only monomial surviving these derivatives is the target. -/
theorem weighted_survivor {n k : ℕ} (a b : Index n k) (hm : mass (exponent a) = mass (exponent b))
    (hle : offset b ≤ exponent a) : a=b := by
  let d := exponent a - offset b
  have h1 : d + offset b = exponent a := tsub_add_cancel_of_le hle
  have h2 := congrArg mass h1; have h3 := congrArg mass (offset_add b)
  rw [mass_add] at h2; rw [mass_add, mass_first] at h3
  have hD := atom_of_mass_one d (by omega : mass d = n+1)
  have e : exponent a = exponent b := by rw [← h1, hD, add_comm (Finsupp.single (0 : Fin (n+1)) 1), offset_add]
  apply Subtype.ext; funext i; apply Fin.ext; exact congrArg (fun p : Fin (n+1) →₀ ℕ => p i) e

def counts {n : ℕ} : List (Fin (n+1)) → Fin (n+1) →₀ ℕ
  | [] => 0
  | i::is => counts is + Finsupp.single i 1

def partials {n : ℕ} : List (Fin (n+1)) → Poly n →ₗ[ℝ] Poly n
  | [] => LinearMap.id
  | i::is => (pderiv i).toLinearMap.comp (partials is)

def factor {n : ℕ} (e c : Fin (n+1) →₀ ℕ) : ℕ := ∏ i, (e i).descFactorial (c i)

private theorem factor_succ {n : ℕ} (e c : Fin (n+1) →₀ ℕ) (i : Fin (n+1)) :
    factor e (c + Finsupp.single i 1) = factor e c * (e i - c i) := by
  unfold factor
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      ← Finset.prod_erase_mul Finset.univ (fun j => (e j).descFactorial (c j)) (Finset.mem_univ i)]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.descFactorial_succ]
  have h : (∏ j ∈ Finset.univ.erase i, (e j).descFactorial (c j + Finsupp.single i 1 j)) =
      ∏ j ∈ Finset.univ.erase i, (e j).descFactorial (c j) := by
    apply Finset.prod_congr rfl; intro j hj
    simp [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h]; ring

theorem partials_monomial {n : ℕ} (is : List (Fin (n+1))) (e : Fin (n+1) →₀ ℕ) (r : ℝ) :
    partials is (monomial e r) = monomial (e-counts is) (r * factor e (counts is)) := by
  induction is with
  | nil => simp [counts, partials, factor]
  | cons i is ih =>
    change pderiv i (partials is (monomial e r)) = _
    rw [ih, pderiv_monomial]; simp only [counts, factor_succ, Nat.cast_mul, tsub_add_eq_tsub_tsub, Finsupp.tsub_apply, mul_assoc]

/-- The coordinate list has exactly the prescribed multiplicities. -/
def translations {n k : ℕ} (b : Index n k) : List (Fin (n+1)) := (offset b).toMultiset.toList

private theorem counts_apply {n : ℕ} (is : List (Fin (n+1))) (j : Fin (n+1)) : counts is j = is.count j := by
  induction is with
  | nil => simp [counts]
  | cons i is ih => by_cases h : i=j <;> simp_all [counts]

@[simp] theorem counts_translations {n k : ℕ} (b : Index n k) : counts (translations b) = offset b := by
  ext i; rw [counts_apply, translations, ← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]

private theorem fail_factor {n : ℕ} {e c : Fin (n+1) →₀ ℕ} (h : ¬c ≤ e) : factor e c = 0 := by
  have hn : ∃ j, e j < c j := by by_contra! hn; exact h hn
  obtain ⟨j,hj⟩ := hn
  exact Finset.prod_eq_zero (Finset.mem_univ j) (Nat.descFactorial_of_lt hj)

def multiFactorial {n k : ℕ} (b : Index n k) : ℕ := ∏ j, (exponent b j).factorial

private theorem factor_target {n k : ℕ} (b : Index n k) : factor (exponent b) (offset b) = multiFactorial b := by
  apply Finset.prod_congr rfl; intro j _
  have h : offset b j ≤ exponent b j := Nat.sub_le _ _
  have e := Nat.factorial_mul_descFactorial h
  have hj := congrArg (fun p : Fin (n+1) →₀ ℕ => p j) (offset_add b)
  change offset b j + Finsupp.single 0 1 j = exponent b j at hj
  have hr : exponent b j - offset b j = Finsupp.single 0 1 j := by omega
  rw [hr] at e; by_cases h0 : j=0 <;> simp_all [eq_comm]

/-- The constant-translation term in the iterated bracket is exactly `γ·β!·ξ_β·x₁`. -/
theorem partials_projector {n k : ℕ} (hk : 2 ≤ k) (ξ : Units n k) (b : Index n k) :
    partials (translations b) (projector n k (eigNode 0 (exponent b)) (B ξ) 0) =
      monomial (Finsupp.single 0 1) (amplitude n k * sign (ξ b) * multiFactorial b) := by
  rw [projector_input hk ξ b, Finset.sum_apply, map_sum, Finset.sum_eq_single b]
  · simp only [atom, ite_true, partials_monomial, counts_translations, factor_target]
    congr 1; have t := offset_add b; rw [← t]; simp
  · intro a _ hab
    split_ifs with hm
    · have hh : ¬offset b ≤ exponent a := fun h => hab (weighted_survivor a b hm.symm h)
      simp [atom, partials_monomial, fail_factor hh]
    · simp
  · simp

end PredictiveMemory.LowerFamily
