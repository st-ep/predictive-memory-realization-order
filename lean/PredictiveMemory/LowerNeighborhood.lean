import PredictiveMemory.LowerFamilyRate
import PredictiveMemory.AdaptiveGram

noncomputable section
open Real Filter
namespace PredictiveMemory.LowerFamily
abbrev indexDim (n k : ℕ) := Fintype.card (Index n k)

theorem k_le_index (n k : ℕ) (hk : 0<k) :
    k ≤ (4*(n+1))*indexDim n k := by
  have hw : k < (width n k+1)*(4*(n+1)) := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0<4*(n+1))).1
    rw [← Nat.div_div_eq_div_mul]; exact Nat.lt_succ_self _
  have hpow : width n k+1 ≤ (width n k+1)^(n+1) := by
    simpa using (Nat.pow_le_pow_right (by omega : 0<width n k+1) (by omega : 1≤n+1))
  rw [Nat.mul_comm] at hw
  exact hw.le.trans (Nat.mul_le_mul_left _ (hpow.trans (index_count n k hk).1))

theorem index_pos (n k : ℕ) (hk : 0<k) : 0 < indexDim n k :=
  lt_of_lt_of_le (by positivity : 0<(width n k+1)^(n+1)) (index_count n k hk).1

/-- The support of the near-origin estimates loses only an exponential in the
index count, including the square root of the full sign population. -/
theorem neighborhood_scale (n C : ℕ) {ζ : ℝ} (hζ : 0<ζ) :
    ∃ c : ℝ, 0<c ∧ ∀ k : ℕ, 0<k →
      let d := indexDim n k
      let r := (((k:ℝ)+1)^C*2^d)⁻¹
      let η := exp (-(c*d))
      η ≤ r/4 ∧ (4*16^d/r+16^d)*η*sqrt (N n k) ≤ ζ := by
  let A : ℝ := 4*((n:ℝ)+1)+1
  let c := 13 + C*A + |log ζ|
  refine ⟨c,by dsimp [c,A]; positivity,?_⟩
  intro k hk
  let d := indexDim n k
  have hd : (1:ℝ) ≤ d := by exact_mod_cast index_pos n k hk
  have hkl : (k:ℝ)+1 ≤ A*d := by
    have hkr : (k:ℝ) ≤ (4*((n:ℝ)+1))*(d:ℝ) := by exact_mod_cast k_le_index n k hk
    dsimp [A]; nlinarith
  have hlog : log ((k:ℝ)+1) ≤ A*d := (log_le_self (by positivity)).trans hkl
  have hkp : ((k:ℝ)+1)^C ≤ exp ((C:ℝ)*A*d) := by
    rw [← exp_log (by positivity : 0<(k:ℝ)+1),← exp_nat_mul]
    apply exp_le_exp.mpr; nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) C)]
  have htwo : (2:ℝ)^d ≤ exp (d:ℝ) := by
    rw [← mul_one (d:ℝ),exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
  have h16 : (16:ℝ)^d ≤ exp (4*(d:ℝ)) := by
    rw [show (16:ℝ)=2^4 by norm_num,← pow_mul,Nat.mul_comm 4 d,pow_mul]
    exact (pow_le_pow_left₀ (by positivity) htwo 4).trans_eq (exp_nat_mul (d:ℝ) 4).symm
  have hden : ((k:ℝ)+1)^C*2^d ≤ exp ((C:ℝ)*A*d+d) := by
    rw [exp_add]; exact mul_le_mul hkp htwo (by positivity) (exp_pos _).le
  have hden1 : (1:ℝ) ≤ ((k:ℝ)+1)^C*2^d :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) k])) (one_le_pow₀ (by norm_num))
  have hsqr : sqrt (N n k) ≤ exp (d:ℝ) := by
    have hN : (N n k:ℝ) = (2:ℝ)^d := by exact_mod_cast sign_count (Index n k)
    rw [hN]; exact le_trans ((Real.sqrt_le_iff).2 ⟨by positivity,by nlinarith [sq_nonneg ((2:ℝ)^d-1),one_le_pow₀ (n:=d) (show (1:ℝ) ≤ 2 by norm_num)]⟩) htwo
  have hζ' : -|log ζ| ≤ log ζ := neg_abs_le _
  have hζd := mul_le_mul_of_nonneg_left hd (abs_nonneg (log ζ))
  have ha : ((k:ℝ)+1)^C*2^d*exp (-(c*d)) ≤ exp (-12*(d:ℝ)-|log ζ| *(d:ℝ)) := by
    apply (mul_le_mul_of_nonneg_right hden (exp_pos _).le).trans_eq
    rw [← exp_add]; congr 1; dsimp [c]; ring
  let den := ((k:ℝ)+1)^C*2^d
  let e := exp (-(c*d))
  have hdpos : 0 < den := by dsimp [den]; positivity
  have hexp4 : (4:ℝ) ≤ exp (12*(d:ℝ)+|log ζ| *d) := by
    linarith [add_one_le_exp (12*(d:ℝ)+|log ζ| *d),mul_nonneg (abs_nonneg (log ζ)) (Nat.cast_nonneg (α:=ℝ) d)]
  have hexp5 : (5:ℝ) ≤ exp (7*(d:ℝ)) := by linarith [add_one_le_exp (7*(d:ℝ))]
  change e ≤ den⁻¹/4 ∧ (4*16^d/den⁻¹+16^d)*e*sqrt (N n k) ≤ ζ
  constructor
  · rw [inv_eq_one_div,div_div,le_div_iff₀ (mul_pos hdpos (by norm_num))]
    have hhalf : exp (-12*(d:ℝ)-|log ζ| *d) ≤ 1/4 := by
      rw [show -12*(d:ℝ)-|log ζ| *d = -(12*(d:ℝ)+|log ζ| *d) by ring,exp_neg,one_div]
      exact inv_anti₀ (by norm_num) hexp4
    change den*e ≤ _ at ha
    linarith [ha.trans hhalf]
  · rw [div_inv_eq_mul]
    have hcoeff : 4*16^d*den+16^d ≤ 5*(16^d*den) := by
      have hh := mul_le_mul_of_nonneg_left hden1 (show 0≤(16:ℝ)^d by positivity)
      change 1 ≤ den at hden1
      change (16:ℝ)^d*1 ≤ 16^d*den at hh
      linarith
    have h : (4*16^d*den+16^d)*e*sqrt (N n k) ≤ 5*((16:ℝ)^d*(den*e))*sqrt (N n k) := by
      convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (exp_pos _).le) (sqrt_nonneg (N n k)) using 1; ring
    apply h.trans
    calc
      _ ≤ 5*(exp (4*d)*exp (-12*d-|log ζ| *d))*exp (d:ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul h16 ha (mul_nonneg hdpos.le (exp_pos _).le) (exp_pos _).le) (by norm_num)) hsqr (sqrt_nonneg _) (by positivity)
      _ = 5*exp (-(7*(d:ℝ)))*exp (-|log ζ| *d) := by
        simp only [mul_assoc,← exp_add]; congr 2; ring
      _ ≤ 1*exp (-|log ζ| *d) := by
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        rw [exp_neg,← div_eq_mul_inv]; exact (div_le_one (exp_pos _)).2 hexp5
      _ ≤ ζ := by rw [one_mul]; exact (exp_le_exp.mpr (by nlinarith only [hζd,hζ'])).trans_eq (exp_log hζ)
end PredictiveMemory.LowerFamily
