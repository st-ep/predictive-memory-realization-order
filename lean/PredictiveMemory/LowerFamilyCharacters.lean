import PredictiveMemory.LowerFamilyJets

/-! The selector identities on the two lifted observables at the physical origin. -/
noncomputable section
open scoped BigOperators
open Finset MvPolynomial
namespace PredictiveMemory.LowerFamily

/-- The coefficient of the scalar variational observable `v p(x)` after one lifted derivation. -/
def readStep {n : ℕ} (V : Field n) (p : Poly n) : Poly n :=
  (∑ i, V i * pderiv i p) + pderiv 0 (V 0) * p

def readProducts {n k : ℕ} (ξ : Units n k) : List (Index n k) → Poly n
  | [] => 1
  | b::bs => readStep (selector ξ b) (readProducts ξ bs)

def writeProducts {n k : ℕ} (ξ : Units n k) : List (Index n k) → Field n
  | [] => B ξ
  | b::bs => bracket (selector ξ b) (writeProducts ξ bs)

theorem readStep_zero {n k : ℕ} (hk : 2 ≤ k) (ξ : Units n k) (b : Index n k) (p : Poly n) :
    eval (0 : State (n+1)) (readStep (selector ξ b) p) = sign (ξ b) * eval 0 p := by
  simp only [readStep,map_add,map_sum,map_mul,(selector_jet hk ξ b _ 0).1,zero_mul,Finset.sum_const_zero,zero_add,
    (selector_jet hk ξ b 0 0).2,ite_true,and_self]

theorem writeStep_zero {n k : ℕ} (hk : 2 ≤ k) (ξ : Units n k) (b : Index n k) (V : Field n) (i : Fin (n+1)) :
    eval (0 : State (n+1)) (bracket (selector ξ b) V i) =
      if i=0 then -(sign (ξ b) * eval 0 (V 0)) else 0 := by
  simp only [bracket,map_sub,map_sum,map_mul,(selector_jet hk ξ b _ 0).1,(selector_jet hk ξ b _ _).2,
    zero_mul,Finset.sum_const_zero,zero_sub]
  by_cases hi : i=0 <;> simp [hi,mul_comm]

private theorem polynomial_zero {n k : ℕ} (ξ : Units n k) : polynomial ξ (0 : State (n+1)) = 0 := by
  unfold polynomial; apply mul_eq_zero_of_right; apply Finset.sum_eq_zero; intro a _
  have h : mono a (0 : State (n+1)) = 0 := Finset.prod_eq_zero (Finset.mem_univ 0) (zero_pow a.property.2.2.ne')
  simp [h]

private theorem B_at_zero {n k : ℕ} (ξ : Units n k) (i : Fin (n+1)) : eval (0 : State (n+1)) (B ξ i) = 1/8 := by
  rw [eval_B]; simp [law,polynomial_zero]

private theorem read_list {n k : ℕ} (hk : 2 ≤ k) (ξ : Units n k) (bs : List (Index n k)) :
    eval (0 : State (n+1)) (readProducts ξ bs) = (bs.map (fun b => sign (ξ b))).prod := by
  induction bs with
  | nil => simp [readProducts]
  | cons b bs ih => rw [readProducts,readStep_zero hk,ih]; rfl

private theorem write_list {n k : ℕ} (hk : 2 ≤ k) (ξ : Units n k) (bs : List (Index n k)) :
    eval (0 : State (n+1)) (writeProducts ξ bs 0) = (-1:ℝ)^bs.length * (1/8) * (bs.map (fun b => sign (ξ b))).prod := by
  induction bs with
  | nil => rw [writeProducts,B_at_zero]; norm_num
  | cons b bs ih => rw [writeProducts,writeStep_zero hk]; simp only [ite_true,ih,List.length_cons,List.map_cons,List.prod_cons,pow_succ]; ring

/-- The empty set reads the unperturbed `v=1`. All subsets give the actual Walsh characters. -/
theorem read_character {n k : ℕ} (hk : 2 ≤ k) (ξ : Units n k) (S : Finset (Index n k)) :
    eval (0 : State (n+1)) (readProducts ξ S.toList) = character S ξ := by
  rw [read_list hk, Finset.prod_map_toList]; rfl

/-- For all nonempty subsets, the vector-valued writing observable is exactly a signed Walsh
character in the first coordinate and zero in every transverse coordinate. -/
theorem write_character {n k : ℕ} (hk : 2 ≤ k) (ξ : Units n k) (S : Finset (Index n k)) (hS : S.Nonempty)
    (i : Fin (n+1)) : eval (0 : State (n+1)) (writeProducts ξ S.toList i) =
      if i=0 then (-1:ℝ)^S.card * (1/8) * character S ξ else 0 := by
  split_ifs with hi
  · subst i; rw [write_list hk, Finset.length_toList, Finset.prod_map_toList]; rfl
  · have h : S.toList ≠ [] := by intro he; exact hS.ne_empty (Finset.toList_eq_nil.mp he)
    cases he : S.toList with
    | nil => contradiction
    | cons b bs => rw [writeProducts,writeStep_zero hk,if_neg hi]

end PredictiveMemory.LowerFamily
