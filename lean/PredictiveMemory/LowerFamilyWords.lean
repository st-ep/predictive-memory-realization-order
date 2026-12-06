import PredictiveMemory.LowerFamilyJets

/-! An explicit common Lie expression and size estimates for the short selectors. -/
noncomputable section
open scoped BigOperators
open Finset MvPolynomial
namespace PredictiveMemory.LowerFamily

inductive LieExpr where
  | drift | input | add (a b : LieExpr) | scale (c : ℝ) (a : LieExpr) | comm (a b : LieExpr)

namespace LieExpr

def field {n k : ℕ} (ξ : Units n k) : LieExpr → Field n
  | drift => A n
  | input => B ξ
  | add a b => field ξ a + field ξ b
  | scale c a => c • field ξ a
  | comm a b => bracket (field ξ a) (field ξ b)

def length : LieExpr → ℕ
  | drift | input => 1
  | add a b => max a.length b.length
  | scale _ a => a.length
  | comm a b => a.length + b.length

/-- Absolute cost in the two pulse letters `Q₊,Q₋`. The input field is
`4(Q₊−Q₋)`, while the drift is `(Q₊+Q₋)/2`. -/
def cost : LieExpr → ℝ
  | drift => 1
  | input => 8
  | add a b => a.cost+b.cost
  | scale c a => |c| *a.cost
  | comm a b => 2*a.cost*b.cost

theorem cost_nonneg (a : LieExpr) : 0 ≤ a.cost := by induction a <;> simp only [cost] <;> positivity

def step (u v : ℝ) (a : LieExpr) := scale (u-v)⁻¹ (add (comm drift a) (scale (-v) a))

private theorem step_field {n k : ℕ} (ξ : Units n k) (u v : ℝ) (a : LieExpr) :
    (step u v a).field ξ = Polynomial.aeval (adA n) (Lagrange.basisDivisor u v) (a.field ξ) := by
  simp [step,field,← adA_eq_bracket,Lagrange.basisDivisor,Module.End.mul_apply,Module.algebraMap_end_apply,sub_eq_add_neg]

def factors (u : ℝ) (a : LieExpr) : List ℝ → LieExpr
  | [] => a
  | v::vs => step u v (factors u a vs)

private theorem factors_field {n k : ℕ} (ξ : Units n k) (u : ℝ) (a : LieExpr) (vs : List ℝ) :
    (factors u a vs).field ξ = Polynomial.aeval (adA n) ((vs.map (Lagrange.basisDivisor u)).prod) (a.field ξ) := by
  induction vs with
  | nil => simp [factors]
  | cons v vs ih => simp [factors,step_field,ih,Module.End.mul_apply]

private theorem factors_length (u : ℝ) (a : LieExpr) (vs : List ℝ) :
    (factors u a vs).length = a.length+vs.length := by
  induction vs with
  | nil => simp [factors]
  | cons v vs ih => simp only [factors,step,length,ih,List.length_cons]; omega

private theorem factors_cost {u G : ℝ} (hG : 0 ≤ G) (a : LieExpr) (vs : List ℝ)
    (h : ∀ v ∈ vs, |(u-v)⁻¹| *(2+|v|) ≤ G) : (factors u a vs).cost ≤ G^vs.length*a.cost := by
  induction vs with
  | nil => simp [factors]
  | cons v vs ih =>
    have hv := h v (by simp)
    have hw := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [factors,step,cost,abs_neg,mul_one,List.length_cons,pow_succ]
    calc
      _ = |(u-v)⁻¹| *(2+|v|)*(factors u a vs).cost := by ring
      _ ≤ G*(G^vs.length*a.cost) := mul_le_mul hv hw (cost_nonneg _) hG
      _ = _ := by ring

def interpolate {ι : Type*} [DecidableEq ι] (S : Finset ι) (v : ι → ℝ) (j : ι) : LieExpr :=
  factors (v j) input ((S.erase j).toList.map v)

private theorem interpolate_field {ι : Type*} [DecidableEq ι] (S : Finset ι) (v : ι → ℝ) (j : ι)
    {n k : ℕ} (ξ : Units n k) : (interpolate S v j).field ξ =
      Polynomial.aeval (adA n) (Lagrange.basis S v j) (B ξ) := by
  rw [interpolate,factors_field]; simp [Lagrange.basis,Finset.prod_map_toList,field,List.map_map,Function.comp_def]

private theorem interpolate_length {ι : Type*} [DecidableEq ι] (S : Finset ι) (v : ι → ℝ) (j : ι) :
    (interpolate S v j).length ≤ 1+S.card := by
  simp [interpolate,factors_length,length,Finset.card_erase_le]

private theorem interpolate_cost {ι : Type*} [DecidableEq ι] (S : Finset ι) (v : ι → ℝ) (j : ι)
    {G : ℝ} (hG : 1 ≤ G) (h : ∀ a ∈ S, a≠j → |(v j-v a)⁻¹| *(2+|v a|) ≤ G) :
    (interpolate S v j).cost ≤ G^S.card * 8 := by
  apply (factors_cost (by linarith : 0 ≤ G) input _ ?_).trans
  · simp only [List.length_map,Finset.length_toList,cost]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hG (Finset.card_erase_le (s:=S) (a:=j))) (by norm_num)
  · intro q hq; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    have := Finset.mem_erase.mp (Finset.mem_toList.mp ha); exact h a this.2 this.1

private theorem node_inverse {n : ℕ} {a b : ℤ} (h : a≠b) : |(eigenvalue n a-eigenvalue n b)⁻¹| ≤ n+1 := by
  have hh : (1:ℝ) ≤ |(a:ℝ)-b| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h)
  unfold eigenvalue; rw [← sub_div,abs_inv,abs_div,abs_of_pos (by positivity : 0<(n+1:ℝ)),inv_div]
  apply (div_le_iff₀ (by linarith)).2; exact le_mul_of_one_le_right (by positivity) hh

private theorem node_abs {n k : ℕ} {v : ℤ} (h : v ∈ nodes n k) : |eigenvalue n v| ≤ 2*(k+k/4+1 : ℕ) := by
  rcases Finset.mem_union.mp h with h|h <;> obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
  · have he : eigenvalue n (eigNode a 0) = rate a := by simp [eigenvalue,eigNode,rate,mass]
    rw [he, abs_of_nonneg (by linarith [(rate_bounds a).1])]; push_cast; linarith [(rate_bounds a).2,Nat.cast_nonneg (α:=ℝ) (k/4)]
  · have hu := mass_upper a
    have hu' : (mass (exponent a) : ℝ) ≤ 2*(n+1:ℝ)*(k+k/4 : ℕ) := by exact_mod_cast hu
    have hh : (0:ℝ) < n+1 := by positivity
    unfold eigenvalue eigNode; rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,abs_div,abs_of_pos hh]
    apply (div_le_iff₀ hh).mpr; apply abs_le.mpr
    simp only [rateNum,Fin.val_zero,Nat.add_zero,Nat.cast_succ]; push_cast at *
    constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) (mass (exponent a)),Nat.cast_nonneg (α:=ℝ) (k/4),Nat.cast_nonneg (α:=ℝ) k,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) k),mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) (k/4))]

def translate {n : ℕ} (j : Fin (n+1)) : LieExpr := scale 8 (interpolate Finset.univ rate j)

theorem translate_field {n k : ℕ} (ξ : Units n k) (j : Fin (n+1)) : (translate j).field ξ = translation ξ j := by
  simp only [translate,field,interpolate_field,translation]

theorem translate_size {n : ℕ} (j : Fin (n+1)) :
    (translate j).length ≤ n+2 ∧ (translate j).cost ≤ 64*(4*(n+1:ℝ))^(n+1) := by
  constructor
  · simpa [translate,length,Nat.add_comm 1] using interpolate_length Finset.univ rate j
  · have hn : (1:ℝ) ≤ 4*(n+1:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hc := interpolate_cost Finset.univ rate j hn (fun a _ ha => by
      have hne : ((rateNum j : ℕ) : ℤ) ≠ (rateNum a : ℕ) := by
        intro he; apply ha; apply Fin.ext; unfold rateNum at he; omega
      have h := node_inverse (n:=n) hne
      change |(rate j-rate a)⁻¹| ≤ n+1 at h
      have h' : 2+|rate a| ≤ 4 := by rw [abs_of_nonneg (by linarith [(rate_bounds a).1])]; linarith [(rate_bounds a).2]
      exact (mul_le_mul h h' (by positivity) (by positivity)).trans_eq (by ring))
    simp only [Finset.card_univ,Fintype.card_fin] at hc
    simp only [translate,cost]; norm_num; linarith

private def nest {n : ℕ} (E : LieExpr) : List (Fin (n+1)) → LieExpr
  | [] => E
  | i::is => comm (translate i) (nest E is)

private theorem nest_field {n k : ℕ} (ξ : Units n k) (E : LieExpr) (is : List (Fin (n+1))) :
    (nest E is).field ξ = iterBrackets (translation ξ) (E.field ξ) is := by
  induction is with
  | nil => rfl
  | cons j is ih => simp [nest,field,translate_field,iterBrackets,ih]

private theorem nest_length {n : ℕ} (E : LieExpr) (is : List (Fin (n+1))) :
    (nest E is).length ≤ is.length*(n+2)+E.length := by
  induction is with
  | nil => simp [nest]
  | cons j is ih => simp only [nest,length,List.length_cons,Nat.add_mul,one_mul]; have := (translate_size j).1; omega

private theorem nest_cost {n : ℕ} (E : LieExpr) (is : List (Fin (n+1))) :
    (nest E is).cost ≤ (128*(4*(n+1:ℝ))^(n+1))^is.length*E.cost := by
  induction is with
  | nil => simp [nest]
  | cons j is ih =>
    simp only [nest,cost,List.length_cons,pow_succ]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (translate_size j).2 zero_le_two) ih (cost_nonneg _) (by positivity)).trans_eq; ring

/-- A single syntax tree for every sign assignment in the population. -/
def select {n k : ℕ} (b : Index n k) : LieExpr :=
  scale (amplitude n k * multiFactorial b : ℝ)⁻¹
    (nest (interpolate (nodes n k) (eigenvalue n) (eigNode 0 (exponent b))) (translations b))

theorem select_field {n k : ℕ} (ξ : Units n k) (b : Index n k) : (select b).field ξ = selector ξ b := by
  simp [select,field,nest_field,selector,interpolate_field,projector]

theorem select_length {n k : ℕ} (b : Index n k) :
    (select b).length ≤ (k+k/4)*(n+2) + (1+(2*(n+1)*(k+k/4)+2*(n+1)+1)) := by
  have hl := translation_length b; have hd : degree (exponent b) ≤ k+k/4 := b.property.2.1
  apply (nest_length _ _).trans
  apply Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
  exact (interpolate_length _ _ _).trans (Nat.add_le_add_left (nodes_count n k) 1)

theorem select_cost {n k : ℕ} (b : Index n k) : (select b).cost ≤
    (amplitude n k)⁻¹ * ((128*(4*(n+1:ℝ))^(n+1))^(k+k/4) *
      (((n+1:ℝ)*(2+2*(k+k/4+1 : ℕ)))^(2*(n+1)*(k+k/4)+2*(n+1)+1) * 8)) := by
  have hA := amplitude_pos n k
  have hmf : 0 < multiFactorial b := Finset.prod_pos (fun _ _ => Nat.factorial_pos _)
  have hi : |(amplitude n k * multiFactorial b : ℝ)⁻¹| ≤ (amplitude n k)⁻¹ := by
    rw [abs_of_pos (by positivity)]; apply inv_anti₀ hA; exact le_mul_of_one_le_right hA.le (by exact_mod_cast hmf)
  have hb : 1 ≤ (n+1:ℝ)*(2+2*(k+k/4+1 : ℕ)) := one_le_mul_of_one_le_of_one_le (by simp) (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) (k/4)])
  have hf := interpolate_cost (nodes n k) (eigenvalue n) (eigNode 0 (exponent b)) hb (fun j hj hne =>
    mul_le_mul (node_inverse hne.symm) (add_le_add_right (node_abs hj) _) (by positivity) (by positivity))
  apply (mul_le_mul hi (nest_cost _ _) (cost_nonneg _) (by positivity)).trans
  have hl := translation_length b; have hd : degree (exponent b) ≤ k+k/4 := b.property.2.1
  have hn : (1:ℝ) ≤ 128*(4*(n+1:ℝ))^(n+1) := one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hA.le)
  apply mul_le_mul (pow_le_pow_right₀ hn (by omega : (translations b).length ≤ k+k/4)) _ (cost_nonneg _) (by positivity)
  exact hf.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (nodes_count n k)) (by norm_num))

end LieExpr
end PredictiveMemory.LowerFamily
