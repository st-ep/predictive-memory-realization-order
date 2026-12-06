import PredictiveMemory.LowerFamilyDerivative

/-! The low-degree jets of the short Lie selectors. The error filtration keeps track of
all appearances of a nonlinear part of a translation simultaneously. -/
noncomputable section
open scoped BigOperators Pointwise
open Finset MvPolynomial
namespace PredictiveMemory.LowerFamily

def degree {n : ℕ} (e : Fin (n+1) →₀ ℕ) : ℕ := ∑ j, e j

/-- All nonzero monomials have degree at least `r`. Integer thresholds allow the
ordinary derivative rule `r ↦ r-1` even for constants. -/
def Vanishes {n : ℕ} (r : ℤ) (p : Poly n) := ∀ e ∈ p.support, r ≤ (degree e : ℤ)

def VanishesField {n : ℕ} (r : ℤ) (V : Field n) := ∀ i, Vanishes r (V i)

theorem Vanishes.mono {n : ℕ} {p q : ℤ} {V : Poly n} (h : Vanishes q V) (hl : p ≤ q) : Vanishes p V :=
  fun e he => hl.trans (h e he)

private theorem vanishes_zero (n : ℕ) (r : ℤ) : Vanishes r (0 : Poly n) := by simp [Vanishes]

private theorem vanishes_monomial {n : ℕ} {r : ℤ} {e : Fin (n+1) →₀ ℕ} (he : r ≤ (degree e : ℤ)) (a : ℝ) :
    Vanishes r (monomial e a) := by
  intro s hs; have := Finset.mem_singleton.mp (support_monomial_subset hs); simpa [this] using he

private theorem vanishes_sum {n : ℕ} {r : ℤ} {ι : Type*} (S : Finset ι) (p : ι → Poly n)
    (h : ∀ i ∈ S, Vanishes r (p i)) : Vanishes r (∑ i ∈ S, p i) := by
  classical intro e he; obtain ⟨i,hi,hp⟩ := Finset.mem_biUnion.mp (support_sum he); exact h i hi e hp

private theorem Vanishes.smul {n : ℕ} {r : ℤ} {p : Poly n} (h : Vanishes r p) (c : ℝ) : Vanishes r (c • p) :=
  fun e he => h e (support_smul he)

private theorem Vanishes.add {n : ℕ} {r : ℤ} {p q : Poly n} (h : Vanishes r p) (h' : Vanishes r q) : Vanishes r (p+q) := by
  intro e he; exact (Finset.mem_union.mp (support_add he)).elim (h e) (h' e)

private theorem Vanishes.sub {n : ℕ} {r : ℤ} {p q : Poly n} (h : Vanishes r p) (h' : Vanishes r q) : Vanishes r (p-q) := by
  rw [sub_eq_add_neg]; exact h.add (by simpa only [neg_one_smul] using h'.smul (-1))

private theorem degree_add {n : ℕ} (e d : Fin (n+1) →₀ ℕ) : degree (e+d) = degree e + degree d := by
  simp [degree,Finset.sum_add_distrib]

private theorem Vanishes.mul {n : ℕ} {r s : ℤ} {p q : Poly n} (h : Vanishes r p) (h' : Vanishes s q) : Vanishes (r+s) (p*q) := by
  intro e he; obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (support_mul p q he)
  exact_mod_cast (by rw [degree_add,Nat.cast_add]; exact add_le_add (h x hx) (h' y hy) : r+s ≤ (degree (x+y) : ℤ))

private theorem degree_single {n : ℕ} (i : Fin (n+1)) : degree (Finsupp.single i 1) = 1 := by
  simp [degree,Finsupp.single_apply]

private theorem Vanishes.partial {n : ℕ} {r : ℤ} {p : Poly n} (h : Vanishes r p) (i : Fin (n+1)) : Vanishes (r-1) (pderiv i p) := by
  conv in pderiv i p => rw [as_sum p, map_sum]
  apply vanishes_sum; intro e he; rw [pderiv_monomial]
  by_cases h0 : e i = 0
  · simp only [h0, Nat.cast_zero, mul_zero, monomial_zero]; exact vanishes_zero _ _
  · have le : Finsupp.single i 1 ≤ e := by
      intro j; by_cases hs : j=i
      · subst j; simp; omega
      · simp [Ne.symm hs]
    have hd := congrArg degree (tsub_add_cancel_of_le le)
    rw [degree_add,degree_single] at hd
    apply vanishes_monomial; have := h e he; omega

theorem vanishes_bracket {n : ℕ} {a b : ℤ} {V W : Field n} (hV : VanishesField a V) (hW : VanishesField b W) :
    VanishesField (a+b-1) (bracket V W) := by
  intro i; unfold bracket; apply Vanishes.sub <;> apply vanishes_sum <;> intro j _
  · exact ((hV j).mul ((hW i).partial j)).mono (by omega)
  · exact ((hW j).mul ((hV i).partial j)).mono (by omega)

private theorem bracket_add_left {n : ℕ} (V T W : Field n) : bracket (V+T) W = bracket V W + bracket T W := by
  ext1 i; simp [bracket,add_mul,mul_add,map_add,Finset.sum_add_distrib]; abel

private theorem bracket_sub_right {n : ℕ} (V T W : Field n) : bracket V (T-W) = bracket V T - bracket V W := by
  ext1 i; simp [bracket,sub_mul,mul_sub,map_sub,Finset.sum_sub_distrib]; abel

/-- The constant translations here are the constant parts of short interpolants. -/
def basisField {n : ℕ} (j : Fin (n+1)) : Field n := atom j 0 1

theorem bracket_basis {n : ℕ} (j : Fin (n+1)) (W : Field n) (i : Fin (n+1)) :
    bracket (basisField j) W i = pderiv j (W i) := by
  simp only [bracket,basisField,atom, ← C_apply, apply_ite (pderiv _),pderiv_one,map_zero,
    ite_self,mul_zero,Finset.sum_const_zero,sub_zero, map_one,ite_mul,one_mul,zero_mul, Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- The actual translations use only the n+1 constant-field nodes. -/
def translation {n k : ℕ} (ξ : Units n k) (j : Fin (n+1)) : Field n :=
  (8:ℝ) • Polynomial.aeval (adA n) (Lagrange.basis Finset.univ rate j) (B ξ)

private theorem rate_inj (n : ℕ) : Function.Injective (@rate n) := by
  intro i j h; have hd := (div_left_inj' (by positivity : (n+1:ℝ) ≠ 0)).mp h
  unfold rateNum at hd; apply Fin.ext; exact_mod_cast Nat.add_left_cancel (by exact_mod_cast hd : n+1+i.val = n+1+j.val)

private theorem eigen_polynomial {n : ℕ} (p : Polynomial ℝ) (j : Fin (n+1)) (e : Fin (n+1) →₀ ℕ) (r : ℝ) :
    Polynomial.aeval (adA n) p (atom j e r) = p.eval (eigenvalue n (eigNode j e)) • atom j e r := by
  by_cases h : atom j e r = 0
  · simp [h]
  · exact Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr (adA_atom j e r),h⟩

private theorem const_eigen {n : ℕ} (j : Fin (n+1)) : eigenvalue n (eigNode j 0) = rate j := by simp [eigenvalue,eigNode,rate,mass]

private def residual {n k : ℕ} (ξ : Units n k) (j : Fin (n+1)) : Field n :=
  ∑ a, ((8:ℝ) * (Lagrange.basis Finset.univ rate j).eval (eigenvalue n (eigNode 0 (exponent a)))) •
    atom 0 (exponent a) (amplitude n k * sign (ξ a))

private theorem translation_split {n k : ℕ} (ξ : Units n k) (j : Fin (n+1)) : translation ξ j = basisField j + residual ξ j := by
  have hc (i : Fin (n+1)) : (8:ℝ) • Polynomial.aeval (adA n) (Lagrange.basis Finset.univ rate j)
      (atom i 0 (1/8)) = if i=j then basisField j else 0 := by
    rw [eigen_polynomial,const_eigen]; split_ifs with h
    · subst i; rw [Lagrange.eval_basis_self (rate_inj n).injOn (Finset.mem_univ _),one_smul]
      ext1 l; by_cases h : l=j <;> norm_num [basisField,atom,h,← C_mul',← map_mul]
    · rw [Lagrange.eval_basis_of_ne (Ne.symm h) (Finset.mem_univ _),zero_smul,smul_zero]
  unfold translation B; rw [map_add, map_sum, map_sum,smul_add,Finset.smul_sum,Finset.smul_sum]
  simp only [hc,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  congr 1; apply Finset.sum_congr rfl; intro a _; rw [eigen_polynomial,smul_smul]

private theorem index_vanishes {n k : ℕ} (a : Index n k) (r : ℝ) : VanishesField k (atom 0 (exponent a) r) := by
  intro i; unfold atom; split_ifs
  · apply vanishes_monomial; exact_mod_cast a.property.1
  · exact vanishes_zero _ _

private theorem residual_high {n k : ℕ} (ξ : Units n k) (j : Fin (n+1)) : VanishesField k (residual ξ j) := by
  intro i; unfold residual; rw [Finset.sum_apply]; apply vanishes_sum; intro a _
  exact (index_vanishes _ _ i).smul _

private theorem filtered_high {n k : ℕ} (hk : 2 ≤ k) (ξ : Units n k) (b : Index n k) :
    VanishesField k (projector n k (eigNode 0 (exponent b)) (B ξ)) := by
  intro i; rw [projector_input hk,Finset.sum_apply]; apply vanishes_sum; intro a _; split_ifs
  · exact index_vanishes _ _ _
  · exact vanishes_zero _ _

def iterBrackets {n : ℕ} (T : Fin (n+1) → Field n) (V : Field n) : List (Fin (n+1)) → Field n
  | [] => V
  | i::is => bracket (T i) (iterBrackets T V is)

private theorem iter_basis {n : ℕ} (V : Field n) (is : List (Fin (n+1))) (i : Fin (n+1)) :
    iterBrackets basisField V is i = partials is (V i) := by
  induction is with
  | nil => rfl
  | cons j is ih => rw [iterBrackets,bracket_basis,ih]; rfl

private theorem iter_high {n : ℕ} {k : ℤ} {V : Field n} (hV : VanishesField k V) (T : Fin (n+1) → Field n)
    (is : List (Fin (n+1))) : VanishesField (k-is.length) (iterBrackets T V is) := by
  induction is with
  | nil => simpa [iterBrackets] using hV
  | cons j is ih =>
    have ht : VanishesField 0 (T j) := fun _ _ _ => Int.natCast_nonneg _
    simpa [iterBrackets,sub_sub] using vanishes_bracket ht ih

private theorem short_translation_error {n k : ℕ} (ξ : Units n k) {V : Field n} (hV : VanishesField k V)
    (is : List (Fin (n+1))) : VanishesField (2*(k:ℤ)-is.length)
      (iterBrackets (translation ξ) V is - iterBrackets basisField V is) := by
  induction is with
  | nil => simp only [iterBrackets,sub_self]; exact fun _ => vanishes_zero _ _
  | cons j is ih =>
    let W := iterBrackets basisField V is
    let T := translation ξ j
    let Δ := iterBrackets (translation ξ) V is - W
    have h1 := vanishes_bracket (V:=T) (W:=Δ) (a:=0) (fun _ _ _ => Int.natCast_nonneg _) ih
    have h2 := vanishes_bracket (residual_high ξ j) (iter_high hV basisField is)
    have he : iterBrackets (translation ξ) V (j::is) - iterBrackets basisField V (j::is) =
        bracket T Δ + bracket (residual ξ j) W := by
      simp only [T,Δ,W,iterBrackets,bracket_sub_right,translation_split,bracket_add_left]; abel
    rw [he]; intro i; apply Vanishes.add
    · exact (h1 i).mono (by simp)
    · exact (h2 i).mono (by simp; omega)

theorem translation_length {n k : ℕ} (b : Index n k) : (translations b).length + 1 = degree (exponent b) := by
  have hle : Finsupp.single 0 1 ≤ exponent b := by
    intro i; by_cases h : i=0
    · subst i; simpa [exponent] using b.property.2.2
    · simp [Ne.symm h]
  have h := congrArg degree (tsub_add_cancel_of_le hle)
  change degree (offset b + Finsupp.single 0 1) = _ at h
  rw [degree_add,degree_single] at h
  rw [translations,Multiset.length_toList,Finsupp.card_toMultiset,Finsupp.sum_fintype (offset b) (fun _ => id) (fun _ => rfl)]
  exact h

private theorem inv_mul_factor {n k : ℕ} (b : Index n k) :
    (amplitude n k * multiFactorial b : ℝ) ≠ 0 := by
  have h : 0 < multiFactorial b := Finset.prod_pos (fun _ _ => Nat.factorial_pos _)
  exact mul_ne_zero (amplitude_pos n k).ne' (by exact_mod_cast h.ne')

/-- One short Lie selector, with coefficients independent of the unit signs. -/
def selector {n k : ℕ} (ξ : Units n k) (b : Index n k) : Field n :=
  (amplitude n k * multiFactorial b : ℝ)⁻¹ •
    iterBrackets (translation ξ) (projector n k (eigNode 0 (exponent b)) (B ξ)) (translations b)

/-- Exact degree bound for every nonlinear error monomial in the actual selector. -/
theorem selector_error {n k : ℕ} (hk : 2 ≤ k) (ξ : Units n k) (b : Index n k) :
    VanishesField (2*(k:ℤ) - (translations b).length) (selector ξ b - atom 0 (Finsupp.single 0 1) (sign (ξ b))) := by
  let V := projector n k (eigNode 0 (exponent b)) (B ξ)
  let r := (amplitude n k * multiFactorial b : ℝ)⁻¹
  have he : r • iterBrackets basisField V (translations b) = atom 0 (Finsupp.single 0 1) (sign (ξ b)) := by
    ext1 i; simp only [Pi.smul_apply,iter_basis]; by_cases hi : i=0
    · subst i; simp only [V,partials_projector hk,atom,ite_true,smul_monomial,smul_eq_mul]
      congr 1; dsimp [r]; rw [mul_right_comm (amplitude n k) (sign (ξ b)) (multiFactorial b : ℝ),← mul_assoc,inv_mul_cancel₀ (inv_mul_factor b),one_mul]
    · have hh : V i = 0 := by
        unfold V; rw [projector_input hk,Finset.sum_apply]; apply Finset.sum_eq_zero; intro a _; split_ifs <;> simp [atom,hi]
      simp [hh,atom,hi]
  rw [← he]; unfold selector; change VanishesField _ (r • _ - r • _)
  rw [← smul_sub]; intro i; exact (short_translation_error ξ (filtered_high hk ξ b) (translations b) i).smul _

private theorem vanishes_at_zero {n : ℕ} {p : Poly n} {r : ℤ} (h : Vanishes r p) (hr : 0<r) : eval (0 : State (n+1)) p = 0 := by
  rw [eval_zero]; change coeff 0 p = 0; apply notMem_support_iff.mp; intro he; have hh := h 0 he
  simp [degree] at hh; omega

/-- The value and all first derivatives of the genuine selector at the origin. -/
theorem selector_jet {n k : ℕ} (hk : 2 ≤ k) (ξ : Units n k) (b : Index n k) (i j : Fin (n+1)) :
    eval (0 : State (n+1)) (selector ξ b i) = 0 ∧
    eval (0 : State (n+1)) (pderiv j (selector ξ b i)) = if i=0 ∧ j=0 then sign (ξ b) else 0 := by
  have hL := translation_length b; have hd : degree (exponent b) ≤ k+k/4 := b.property.2.1
  have h := selector_error hk ξ b i
  change Vanishes _ (selector ξ b i - atom 0 (Finsupp.single 0 1) (sign (ξ b)) i) at h
  have h0 := vanishes_at_zero h (by omega); have h1 := vanishes_at_zero (h.partial j) (by omega)
  rw [map_sub,sub_eq_zero] at h0; rw [map_sub,map_sub,sub_eq_zero] at h1; rw [h0,h1]
  by_cases hi : i=0 <;> by_cases hj : j=0 <;>
    simp [atom,hi,hj,pderiv_monomial,constantCoeff_monomial]

theorem translation_zero {n k : ℕ} (hk : 0<k) (ξ : Units n k) (j i : Fin (n+1)) :
    eval (0 : State (n+1)) (translation ξ j i) = if i=j then 1 else 0 := by
  rw [translation_split]; simp only [Pi.add_apply,map_add,vanishes_at_zero (residual_high ξ j i) (by exact_mod_cast hk),add_zero]
  by_cases h : i=j <;> simp [basisField,atom,h]

/-- Evaluation gives the original scalar-input field of the physical law. -/
theorem eval_B {n k : ℕ} (ξ : Units n k) (x : State (n+1)) (i : Fin (n+1)) :
    eval x (B ξ i) = (law ξ).actuator 0 x i := by
  simp only [B,Pi.add_apply,Finset.sum_apply,map_add,map_sum,atom,apply_ite (eval x),eval_monomial,
    Finsupp.prod_zero_index, mul_one, map_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,law]
  by_cases h : i=0
  · subst i
    simp [polynomial,mono,exponent,Finset.mul_sum,mul_assoc]
  · simp [h]

theorem eval_A {n : ℕ} (x : State (n+1)) (i : Fin (n+1)) (ξ : Units n k) :
    eval x (A n i) = (law ξ).drift x i := by simp [A,law]

end PredictiveMemory.LowerFamily
