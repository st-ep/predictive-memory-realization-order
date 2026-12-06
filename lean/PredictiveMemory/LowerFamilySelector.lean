import PredictiveMemory.LowerFamilyFields
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Lagrange

/-! Spectral selection by a polynomial in the actual adjoint action of the diagonal drift. -/

noncomputable section
open scoped BigOperators
open Finset MvPolynomial
namespace PredictiveMemory.LowerFamily

abbrev Poly (n : ℕ) := MvPolynomial (Fin (n+1)) ℝ
abbrev Field (n : ℕ) := Fin (n+1) → Poly n

def exponent {n k : ℕ} (a : Index n k) : Fin (n+1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (a.val j : ℕ)

def mass {n : ℕ} (a : Fin (n+1) →₀ ℕ) : ℕ := ∑ j, rateNum j * a j

def eigNode {n : ℕ} (i : Fin (n+1)) (e : Fin (n+1) →₀ ℕ) : ℤ :=
  (rateNum i : ℤ) - (mass e : ℤ)

def eigenvalue (n : ℕ) (j : ℤ) : ℝ := j/(n+1:ℝ)

def atom {n : ℕ} (i : Fin (n+1)) (e : Fin (n+1) →₀ ℕ) (a : ℝ) : Field n :=
  fun j => if j = i then monomial e a else 0

def A (n : ℕ) : Field n := fun j => C (-rate j) * X j

def B {n k : ℕ} (ξ : Units n k) : Field n :=
  (∑ j, atom j 0 (1/8)) + ∑ a, atom 0 (exponent a) (amplitude n k * sign (ξ a))

def bracket {n : ℕ} (V W : Field n) : Field n :=
  fun i => ∑ j, V j * pderiv j (W i) - ∑ j, W j * pderiv j (V i)

/-- Linear form of bracketing on the left with `A`. -/
def adA (n : ℕ) : Module.End ℝ (Field n) where
  toFun V i := rate i • V i - ∑ j, rate j • (X j * pderiv j (V i))
  map_add' V W := by ext1 i; simp [map_add, mul_add, smul_add, Finset.sum_add_distrib]; abel
  map_smul' c V := by
    ext1 i; simp only [Pi.smul_apply, (pderiv _).map_smul, mul_smul_comm, RingHom.id_apply]
    simp only [smul_comm (rate _) c, ← Finset.smul_sum, smul_sub]

theorem adA_eq_bracket {n : ℕ} (V : Field n) : adA n V = bracket (A n) V := by
  funext i
  simp only [adA, LinearMap.coe_mk, AddHom.coe_mk, bracket, A, pderiv_C_mul, pderiv_X,
    ← C_mul', map_neg,
    neg_mul, Finset.sum_neg_distrib]
  simp [Pi.single_apply, mul_assoc]; ring

private theorem eigenvalue_atom {n : ℕ} (i : Fin (n+1)) (e : Fin (n+1) →₀ ℕ) :
    eigenvalue n (eigNode i e) = rate i - ∑ j, rate j * (e j : ℝ) := by
  simp [eigenvalue, eigNode, rate, mass, Finset.sum_div, mul_div_right_comm, sub_div]

theorem adA_atom {n : ℕ} (i : Fin (n+1)) (e : Fin (n+1) →₀ ℕ) (a : ℝ) :
    adA n (atom i e a) = eigenvalue n (eigNode i e) • atom i e a := by
  ext1 j; by_cases h : j=i
  · subst j; simp only [adA, LinearMap.coe_mk, AddHom.coe_mk, atom, ite_true, Pi.smul_apply,
      X_mul_pderiv_monomial, eigenvalue_atom, sub_smul, Finset.sum_smul]
    congr 1; apply Finset.sum_congr rfl; intro j _
    rw [mul_smul, Nat.cast_smul_eq_nsmul]
  · simp [adA, atom, h]

def nodes (n k : ℕ) : Finset ℤ :=
  (Finset.univ.image fun j : Fin (n+1) => eigNode j 0) ∪
  (Finset.univ.image fun a : Index n k => eigNode 0 (exponent a))

private theorem eigenvalue_inj (n : ℕ) : Function.Injective (eigenvalue n) := by
  intro a b h; unfold eigenvalue at h
  exact_mod_cast (div_left_inj' (by positivity : (n+1:ℝ) ≠ 0)).mp h

def projector (n k : ℕ) (j : ℤ) : Module.End ℝ (Field n) :=
  Polynomial.aeval (adA n) (Lagrange.basis (nodes n k) (eigenvalue n) j)

theorem projector_atom {n k : ℕ} {c : ℤ} (hc : c ∈ nodes n k)
    (i : Fin (n+1)) (e : Fin (n+1) →₀ ℕ) (a : ℝ) (he : eigNode i e ∈ nodes n k) :
    projector n k c (atom i e a) = if c = eigNode i e then atom i e a else 0 := by
  classical
  unfold projector
  by_cases hz : atom i e a = 0
  · simp [hz]
  have hEV : (adA n).HasEigenvector (eigenvalue n (eigNode i e)) (atom i e a) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (adA_atom i e a), hz⟩
  rw [Module.End.aeval_apply_of_hasEigenvector hEV]
  split_ifs with h
  · subst c; rw [Lagrange.eval_basis_self (eigenvalue_inj n).injOn he, one_smul]
  · rw [Lagrange.eval_basis_of_ne h he, zero_smul]

theorem mass_lower {n k : ℕ} (a : Index n k) : (n+1)*k ≤ mass (exponent a) := by
  calc
    _ ≤ (n+1) * ∑ j, (a.val j : ℕ) := Nat.mul_le_mul_left _ a.property.1
    _ ≤ _ := by rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro j _; apply Nat.mul_le_mul_right; simp [rateNum]

theorem mass_upper {n k : ℕ} (a : Index n k) : mass (exponent a) ≤ 2*(n+1)*(k+k/4) := by
  calc
    _ ≤ ∑ j, (2*(n+1)) * (a.val j : ℕ) := by
      apply Finset.sum_le_sum; intro j _; apply Nat.mul_le_mul_right; unfold rateNum; omega
    _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ a.property.2.1

theorem nodes_count (n k : ℕ) : (nodes n k).card ≤ 2*(n+1)*(k+k/4) + 2*(n+1) + 1 := by
  have hs : nodes n k ⊆ Finset.Icc (-(2*(n+1)*(k+k/4) : ℕ) : ℤ) (2*(n+1) : ℕ) := by
    intro j hj; rcases Finset.mem_union.mp hj with h|h <;> obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    · simp only [eigNode, mass, Finsupp.zero_apply, Nat.mul_zero, Finset.sum_const_zero,
        Nat.cast_zero, sub_zero, Finset.mem_Icc, rateNum, Nat.cast_add, Nat.cast_one]; omega
    · have hu := mass_upper i
      simp only [Finset.mem_Icc, eigNode, rateNum, Fin.val_zero, Nat.add_zero]; omega
  have hc := Finset.card_le_card hs
  rw [Int.card_Icc] at hc; omega

/-- The Lagrange polynomial in `ad_A` isolates the entire equal-weight component of `B`. -/
theorem projector_input {n k : ℕ} (hk : 2 ≤ k) (ξ : Units n k) (b : Index n k) :
    projector n k (eigNode 0 (exponent b)) (B ξ) =
      ∑ a : Index n k, if mass (exponent b) = mass (exponent a) then
        atom 0 (exponent a) (amplitude n k * sign (ξ a)) else 0 := by
  have hm (a : Index n k) : eigNode (0 : Fin (n+1)) (exponent a) ∈ nodes n k := by simp [nodes]
  have h0 (i : Fin (n+1)) : eigNode i 0 ∈ nodes n k := by simp [nodes]
  have hconst (j : Fin (n+1)) : eigNode (0 : Fin (n+1)) (exponent b) ≠ eigNode j 0 := by
    have h := mass_lower b; have h2 := Nat.mul_le_mul_left (n+1) hk
    simp only [eigNode, mass, Finsupp.zero_apply, Nat.mul_zero, Finset.sum_const_zero,
      Nat.cast_zero, sub_zero, rateNum, Fin.val_zero, Nat.add_zero] at *; omega
  unfold B; rw [map_add, map_sum, map_sum]
  have hc (i : Fin (n+1)) : projector n k (eigNode 0 (exponent b)) (atom i 0 (1/8)) = 0 := by
    rw [projector_atom (hm b) _ _ _ (h0 i), if_neg (hconst i)]
  simp only [hc, Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr rfl; intro a _
  rw [projector_atom (hm b) _ _ _ (hm a)]
  simp [eigNode]

end PredictiveMemory.LowerFamily
