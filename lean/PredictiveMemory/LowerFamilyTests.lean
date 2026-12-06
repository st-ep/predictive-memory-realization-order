import PredictiveMemory.LowerFamilyLifts
import PredictiveMemory.LowerFamilyScale

/-! Finite common expansions of all Walsh tests and elementary translations in
the allowed positive-pulse directions, including the empty character. -/
noncomputable section
open Finset MvPolynomial
namespace PredictiveMemory.LowerFamily
open LieExpr

def selectorWords {n k : ℕ} (bs : List (Index n k)) : List Term := products (bs.map select)

theorem read_product_word {n k : ℕ} (ξ : Units n k) (bs : List (Index n k)) :
    termsValue (fun s => readOp (signedPulse ξ s)) (selectorWords bs) 1 = readProducts ξ bs := by
  simp only [selectorWords,products_value,List.map_map]
  induction bs with
  | nil => simp [readProducts]
  | cons b bs ih =>
    simp only [List.map_cons,List.prod_cons,Module.End.mul_apply,Function.comp_apply,ih,readProducts]
    rw [← realize_expansion,read_expansion,select_field]; rfl

theorem write_product_word {n k : ℕ} (ξ : Units n k) (bs : List (Index n k)) :
    termsValue (fun s => writeOp (signedPulse ξ s)) (selectorWords bs) (B ξ) = writeProducts ξ bs := by
  simp only [selectorWords,products_value,List.map_map]
  induction bs with
  | nil => simp [writeProducts]
  | cons b bs ih =>
    simp only [List.map_cons,List.prod_cons,Module.End.mul_apply,Function.comp_apply,ih,writeProducts]
    rw [← realize_expansion,write_expansion,select_field]; rfl

theorem selector_word_bounds (n : ℕ) : ∃ C : ℕ, 1≤C ∧ ∀ k, 2≤k → ∀ bs : List (Index n k),
    weight (selectorWords bs) ≤ (k+1:ℝ)^(C*k*bs.length) ∧
    ∀ w∈selectorWords bs, w.2.length≤C*k*bs.length := by
  obtain ⟨C,hC,H⟩ := selector_scale n
  refine ⟨C,hC,?_⟩; intro k hk bs
  have hn (xs : List (Index n k)) : ((xs.map select).map length).sum ≤ C*k*xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]; have := (H k hk x).1; omega
  refine ⟨?_,fun w hw => (products_length _ w hw).trans (hn _)⟩
  simp only [selectorWords,products_cost]; induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.mul_succ,pow_add]
    exact (mul_le_mul (H k hk b).2.1 ih (List.prod_nonneg (fun x hx => by obtain ⟨a,_,rfl⟩:=List.mem_map.mp hx; exact cost_nonneg _)) (by positivity)).trans_eq (mul_comm ..)

private def driftFactors (u : ℝ) : List ℝ → List Term
  | [] => [(1,[])]
  | v::vs => rescale (u-v)⁻¹ (times drift.expand (driftFactors u vs) ++ rescale (-v) (driftFactors u vs))

def translationWords {n : ℕ} (j : Fin (n+1)) : List Term :=
  rescale 8 (driftFactors (rate j) ((Finset.univ.erase j).toList.map rate))

private theorem writing_factors {n k : ℕ} (ξ : Units n k) (u : ℝ) (vs : List ℝ) :
    termsValue (fun s => writeOp (signedPulse ξ s)) (driftFactors u vs) (B ξ) = (factors u input vs).field ξ := by
  induction vs with
  | nil => simp [driftFactors,termsValue,wordValue,factors,field]
  | cons v vs ih =>
    simp only [driftFactors,terms_scale,terms_append,terms_times,write_expansion,LinearMap.smul_apply,LinearMap.add_apply,
      Module.End.mul_apply,ih,factors,step,field]; rfl

theorem translation_word {n k : ℕ} (ξ : Units n k) (j : Fin (n+1)) :
    termsValue (fun s => writeOp (signedPulse ξ s)) (translationWords j) (B ξ) = translation ξ j := by
  rw [← translate_field,translationWords,terms_scale,LinearMap.smul_apply,writing_factors]; rfl

theorem translation_word_bounds (n : ℕ) : ∃ C : ℕ, 1≤C ∧ ∀ j : Fin (n+1),
    weight (translationWords j) ≤ C ∧ ∀ w∈translationWords j, w.2.length ≤ C := by
  let M (j : Fin (n+1)) := ⌈weight (translationWords j)⌉₊ + ((translationWords j).map (fun w => w.2.length)).sum
  refine ⟨1+∑ j, M j, by omega, ?_⟩; intro j
  have hM : M j ≤ ∑ i, M i := Finset.single_le_sum (f:=M) (by simp) (Finset.mem_univ j)
  constructor
  · apply (Nat.le_ceil _).trans; exact_mod_cast (by exact (Nat.le_add_right _ _).trans (hM.trans (Nat.le_add_left ..)) : ⌈weight (translationWords j)⌉₊ ≤ 1+∑ i, M i)
  · intro w hw
    have hm : w.2.length ∈ (translationWords j).map (fun w => w.2.length) := List.mem_map.mpr ⟨w,hw,rfl⟩
    exact (List.le_sum_of_mem hm).trans ((Nat.le_add_left ..).trans (hM.trans (Nat.le_add_left ..)))

end PredictiveMemory.LowerFamily
