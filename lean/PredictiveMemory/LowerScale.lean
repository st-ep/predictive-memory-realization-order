import PredictiveMemory.Statements
import Mathlib.Tactic

/-! Inverting the polynomial cost of an experiment at every small positive
tolerance, with room for the strict output-gap test. -/
noncomputable section
namespace PredictiveMemory

theorem choose_construction_index (n k₀ : ℕ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ δ < 1 ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∃ k : ℕ, k₀ ≤ k ∧ ε < Real.exp (-(B * (k:ℝ)^(2*n+1))) ∧
        c * benchmark n ε ≤ A * (k:ℝ)^n := by
  let D := 2*n+1
  let α := (n:ℝ)/(D:ℝ)
  let b := B+1
  have hb : 0 < b := by dsimp [b]; linarith
  have hD : D ≠ 0 := by dsimp [D]; omega
  have hD' : (D:ℝ) ≠ 0 := by exact_mod_cast hD
  let threshold := b * ((k₀:ℝ)+2)^D
  have hth : 0 < threshold := by dsimp [threshold]; positivity
  let loss := b^α * (2:ℝ)^n
  have hLoss : 0 < loss := by dsimp [loss]; positivity
  refine ⟨A/loss,Real.exp (-threshold),div_pos hA hLoss,Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hth),?_⟩
  intro ε hε he
  have hlog := Real.log_lt_log hε he
  rw [Real.log_exp] at hlog
  have hdigits : digits ε = -Real.log ε := by simp [digits,one_div]
  have hL : threshold < digits ε := by linarith
  have hpos : 0 < digits ε := hth.trans hL
  let x := (digits ε / b) ^ ((D:ℝ)⁻¹)
  have hx : 0 < x := Real.rpow_pos_of_pos (div_pos hpos hb) _
  have hxD : x^D = digits ε / b := Real.rpow_inv_natCast_pow (div_pos hpos hb).le hD
  have hlarge : (k₀:ℝ)+2 < x := by
    apply lt_of_pow_lt_pow_left₀ D hx.le
    rw [hxD,lt_div_iff₀ hb,mul_comm]
    exact hL
  let k := ⌊x⌋₊
  have hk₀ : k₀ ≤ k := Nat.le_floor (by linarith)
  have hk : (k:ℝ) ≤ x := Nat.floor_le hx.le
  have hxk : x < (k:ℝ)+1 := Nat.lt_floor_add_one x
  have hkpos : 0 < (k:ℝ) := by linarith [(show (0:ℝ) ≤ k₀ from Nat.cast_nonneg _)]
  have hmul : b*x^D = digits ε := by rw [hxD]; field_simp
  refine ⟨k,hk₀,?_,?_⟩
  · apply (Real.log_lt_log_iff hε (Real.exp_pos _)).mp
    rw [Real.log_exp]
    have hh : B * (k:ℝ)^D < digits ε := by
      calc B * (k:ℝ)^D < b * (k:ℝ)^D := by
             apply mul_lt_mul_of_pos_right _ (pow_pos hkpos D)
             dsimp [b]; linarith
           _ ≤ b*x^D := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hkpos.le hk D) hb.le
           _ = digits ε := hmul
    linarith
  · have hpow : (x^D)^α = x^n := by
      rw [← Real.rpow_natCast x D, ← Real.rpow_mul hx.le]
      have heq : (D:ℝ)*α = (n:ℝ) := by dsimp [α]; field_simp
      rw [heq,Real.rpow_natCast]
    have hbench : benchmark n ε = b^α*x^n := by
      change digits ε ^ ((n:ℝ)/(2*(n:ℝ)+1)) = _
      have hc : (D:ℝ) = 2*(n:ℝ)+1 := by dsimp [D]; push_cast; ring
      rw [← hc,← hmul,Real.mul_rpow hb.le (pow_nonneg hx.le _)]
      exact congrArg (b^α * ·) hpow
    have h1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by
      exact Nat.floor_pos.mpr (by linarith [(show (0:ℝ) ≤ k₀ from Nat.cast_nonneg _)]))
    have hxn := pow_le_pow_left₀ hx.le (by linarith : x ≤ 2*(k:ℝ)) n
    rw [mul_pow] at hxn
    rw [hbench, div_mul_eq_mul_div, div_le_iff₀ hLoss]
    calc A * (b^α*x^n) ≤ A * (b^α*(2^n*(k:ℝ)^n)) := by gcongr
         _ = A*(k:ℝ)^n*loss := by dsimp [loss]; ring

end PredictiveMemory
