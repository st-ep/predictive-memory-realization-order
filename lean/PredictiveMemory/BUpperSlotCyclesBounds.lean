import PredictiveMemory.BUpperSlotCyclesGrowth

/-! Bounds on all clock repeats, including the initial segment before a
nonnegative complete erase. The erase gain can be chosen after every
forcing coefficient and is independent of the repeat count. -/
noncomputable section
open Set Metric MeasureTheory Real
open scoped NNReal Topology
namespace PredictiveMemory.Cubic.WordPath

theorem erase_gain {e M : ℝ} (he : 0 < e) (hM : 0 ≤ M) :
    ∃ K : ℝ, 1 ≤ K ∧ exp (-K)*M ≤ e := by
  let A := M/e+1
  have hA : 0 < A := add_pos_of_nonneg_of_pos (div_nonneg hM he.le) zero_lt_one
  let K := max 1 (log A)
  refine ⟨K,le_max_left ..,?_⟩
  calc
    exp (-K)*M ≤ exp (-(log A))*M := mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (neg_le_neg (le_max_right ..))) hM
    _ ≤ e := by
      rw [exp_neg,exp_log hA,inv_mul_eq_div,div_le_iff₀ hA]
      dsimp [A]; field_simp; linarith

/-- A scalar with additive growth at most C per unit time and a complete
erase every p units is uniformly bounded, even before its first erase.
The right hand side is independent of the erase gain provided K ≥ 1. -/
theorem periodic_bound {x : ℝ → ℝ} {a p d C I K : ℝ} (ha : 0 ≤ a) (hp : 0 < p)
    (hd : 0 ≤ d) (hfit : d ≤ p) (hC : 0 ≤ C) (hI : |x 0| ≤ I) (hK : 1 ≤ K)
    (hmove : ∀ s t, 0 ≤ s → s ≤ t → |x t| ≤ |x s|+C*(t-s))
    (herase : ∀ k : ℕ, |x (a+p*k+d)| ≤ exp (-K)*|x (a+p*k)|) :
    ∀ t, 0 ≤ t → |x t| ≤ 2*(I+C*max a p)+C*p := by
  let M := 2*(I+C*max a p)
  have hI0 := (abs_nonneg _).trans hI
  have hhalf : exp (-K) ≤ 1/2 := by
    rw [exp_neg,inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [hK,add_one_le_exp K]
  have hM : C*p ≤ M/2 := by
    dsimp [M]
    linarith only [hI0,mul_le_mul_of_nonneg_left (le_max_right a p) hC]
  have hstep (k : ℕ) :
      |x (a+p*k)| ≤ M ∧ (∀ t, 0 ≤ t → t ≤ a+p*k → |x t| ≤ M+C*p) := by
    induction k with
    | zero =>
      simp only [Nat.cast_zero,mul_zero,add_zero]
      have h0 : ∀ t, 0 ≤ t → t ≤ a → |x t| ≤ M := by
        intro t ht hta
        have h := hmove 0 t le_rfl ht
        dsimp [M]
        linarith only [h,hI,hI0,mul_nonneg hC (ha.trans (le_max_left a p)),
          mul_le_mul_of_nonneg_left (hta.trans (le_max_left a p)) hC]
      exact ⟨h0 a ha le_rfl,fun t ht hta => (h0 t ht hta).trans (le_add_of_nonneg_right (mul_nonneg hC hp.le))⟩
    | succ k ih =>
      rw [Nat.cast_succ,mul_add,mul_one,←add_assoc]
      let s := a+p*k
      have hs : 0 ≤ s := add_nonneg ha (mul_nonneg hp.le (Nat.cast_nonneg _))
      have he := (herase k).trans ((mul_le_mul_of_nonneg_right hhalf (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left ih.1 (by norm_num)))
      have hreach := hmove (s+d) (s+p) (add_nonneg hs hd) (by linarith only [hfit])
      constructor
      · change |x (s+p)| ≤ M
        change |x (s+d)| ≤ 1/2*M at he
        linarith only [hreach,he,hM,mul_nonneg hC hd]
      · intro t ht htt
        by_cases hearly : t ≤ s
        · exact ih.2 t ht hearly
        · have h := hmove s t hs (le_of_not_ge hearly)
          change t ≤ s+p at htt
          exact h.trans (add_le_add ih.1 (mul_le_mul_of_nonneg_left (by linarith only [htt]) hC))
  intro t ht
  obtain ⟨k,hk⟩ := exists_nat_ge ((t-a)/p)
  exact (hstep k).2 t ht (by linarith only [(div_le_iff₀ hp).mp hk])

end PredictiveMemory.Cubic.WordPath
