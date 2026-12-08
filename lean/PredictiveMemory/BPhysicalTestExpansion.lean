import PredictiveMemory.BExperimentReturn

/-! Finite Newton monomials before Fourier truncation. Weighted degree is
exactly the Newton order and the total absolute coefficient per order is one.
This keeps separate copies of a crossing label from accumulating a quadratic
loss in the number of factors. -/
noncomputable section
open Finset
namespace PredictiveMemory.BPhysical.TestExpansion
open CubicExperiment

structure Coefficient (k : ℕ) where
  Terms : Type
  [finite : Fintype Terms]
  weight : Terms → ℝ
  length : Terms → ℕ
  degree : (i : Terms) → Fin (length i) → ℕ
  positive : ∀ i t, 0 < degree i t
  sum_degree : ∀ i, ∑ t, degree i t = k
  mass : (∑ i, |weight i|) = 1
  exact_value : ∀ a : ℕ → ℝ, returnCoeff a k = ∑ i, weight i*∏ t, a (degree i t)

attribute [instance] Coefficient.finite

theorem Coefficient.length_le {k : ℕ} (E : Coefficient k) (i : E.Terms) : E.length i ≤ k := by
  apply le_trans _ (E.sum_degree i).le
  simpa using sum_le_sum (s:=univ) (f:=fun _ : Fin (E.length i) => 1) (g:=E.degree i) (fun t _ => E.positive i t)

def coefficients (k : ℕ) : Coefficient k := by
  classical
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k=0
    · subst k
      exact ⟨Unit,fun _ => 1,fun _ => 0,fun _ i => i.elim0,
        fun _ i => i.elim0,by simp,by simp,by intro a; simp [returnCoeff]⟩
    let E := fun j : Fin k => ih j.val j.isLt
    let T := (j : Fin k) × (E j).Terms
    let r := (k:ℝ)
    have hpos : 0 < r := by dsimp [r]; exact_mod_cast Nat.pos_of_ne_zero hk
    let w := fun i : T => -((E i.1).weight i.2)/r
    let d (i : T) : Fin ((E i.1).length i.2+1) → ℕ := Fin.cons (α:=fun _ => ℕ) (k-i.1.val) ((E i.1).degree i.2)
    refine ⟨T,w,fun i => (E i.1).length i.2+1,d,?_,?_,?_,?_⟩
    · intro i t
      refine Fin.cases (by simp [d,i.1.isLt]) (fun t => ?_) t
      simpa [d] using (E i.1).positive i.2 t
    · intro i; rw [Fin.sum_univ_succ]
      simpa only [d,Fin.cons_zero,Fin.cons_succ,(E i.1).sum_degree] using Nat.sub_add_cancel i.1.isLt.le
    · change (∑ i : T, |w i|) = 1
      simp only [w,abs_div,abs_neg,abs_of_pos hpos]
      rw [← sum_div,Fintype.sum_sigma]
      simp only [fun j : Fin k => (E j).mass,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      exact div_self hpos.ne'
    · intro a
      rw [returnCoeff,if_neg hk]
      change _ = ∑ i : T, w i*∏ t, a (d i t)
      rw [Fintype.sum_sigma]
      simp_rw [Fin.prod_univ_succ]
      simp only [d,w,Fin.cons_zero,Fin.cons_succ]
      rw [← sum_neg_distrib,Finset.sum_div]
      apply sum_congr rfl; intro j _
      rw [(E j).exact_value a, sum_mul, ←sum_neg_distrib,Finset.sum_div]
      apply sum_congr rfl; intro i _; dsimp [r]; ring

structure Test (K : ℕ) where
  Terms : Type
  [finite : Fintype Terms]
  weight : Terms → ℝ
  length : Terms → ℕ
  degree : (i : Terms) → Fin (length i) → ℕ
  sum_le : ∀ i, ∑ t, degree i t ≤ K
  length_le : ∀ i, length i ≤ K
  mass : (∑ i, |weight i|) = K+1
  exact_value : ∀ a : ℕ → ℝ, returnTest K a = ∑ i, weight i*∏ t, a (degree i t)

attribute [instance] Test.finite

def polynomial (K : ℕ) : Test K := by
  classical
  let T := (j : Fin (K+1)) × (coefficients j.val).Terms
  refine ⟨T,fun i => (coefficients i.1.val).weight i.2,
    fun i => (coefficients i.1.val).length i.2,fun i => (coefficients i.1.val).degree i.2,
    fun i => ((coefficients i.1.val).sum_degree i.2).le.trans (Nat.le_of_lt_succ i.1.isLt),
    fun i => ((coefficients i.1.val).length_le i.2).trans (Nat.le_of_lt_succ i.1.isLt),?_,?_⟩
  · rw [Fintype.sum_sigma]; simp [Coefficient.mass]
  · intro a
    rw [returnTest,←Fin.sum_univ_eq_sum_range,Fintype.sum_sigma]
    apply sum_congr rfl; intro i _; exact (coefficients i.val).exact_value a

/-- The two masses multiply, and both moments use the very same arrays of
Newton coefficients without reference to either past or future input. -/
theorem pair (K : ℕ) (a b : ℕ → ℝ) :
    returnTest K a*returnTest K b =
      ∑ i : (polynomial K).Terms × (polynomial K).Terms,
        ((polynomial K).weight i.1*(polynomial K).weight i.2)*
          ((∏ j, a ((polynomial K).degree i.1 j))*(∏ j, b ((polynomial K).degree i.2 j))) := by
  rw [(polynomial K).exact_value a,(polynomial K).exact_value b,Fintype.sum_prod_type]
  rw [sum_mul]
  apply sum_congr rfl; intro i _
  rw [mul_sum]
  apply sum_congr rfl; intro j _; ring

end PredictiveMemory.BPhysical.TestExpansion
