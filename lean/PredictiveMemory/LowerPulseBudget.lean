import PredictiveMemory.LowerTime
import PredictiveMemory.LowerPulseWords

noncomputable section
open Real Filter
namespace PredictiveMemory.LowerFamily

private theorem pow_exp_bound {x X : ℝ} {q D : ℕ} (hx : 0≤x) (hX : 0≤X)
    (h : x≤exp X) (hq : q≤D) : x^q ≤ exp (X*D) := by
  apply (pow_le_pow_left₀ hx h _).trans
  rw [← exp_nat_mul,mul_comm X]
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq) hX

/-- Use p samples spaced by exp(-K d)/p. The first conclusion bounds the
total error after multiplying by the sum of all absolute word coefficients.
The second bounds the cost of those coefficients after extrapolation. -/
theorem pulse_budget {A K d r W B : ℝ} {p q : ℕ}
    (hA : 1≤A) (hd : 1≤d) (hp : 1≤p) (hq : q≤p)
    (hK : 8*(A+1)≤K) (hr : 0<r) (hri : r⁻¹ ≤ exp (A*d))
    (_hW : 0≤W) (hW' : W ≤ exp (A*d*p))
    (hB : 0≤B) (hB' : B ≤ exp (A*d)) (hp' : (p:ℝ) ≤ exp (A*d)) :
    let s := exp (-(K*d))/(p:ℝ)
    0<s ∧ p*s<r ∧
    W*(2^p*(((2/r)^q*B)*(p*s/r)^p/(1-p*s/r))) ≤ exp (-d) ∧
    W*(2^p*(2/s)^q) ≤ exp ((K+2*A+2)*d*p) := by
  let h := exp (-(K*d))
  let s := h/(p:ℝ)
  have hpr : 1≤(p:ℝ) := by exact_mod_cast hp
  have hp0 : 0<(p:ℝ) := zero_lt_one.trans_le hpr
  have hA0 : 0≤A := by linarith
  have hd0 : 0≤d := by linarith
  have hpos : 0<h := exp_pos _
  have hs : 0<s := div_pos hpos hp0
  have hps : (p:ℝ)*s=h := by dsimp [s]; field_simp
  have h2 : (2:ℝ)≤exp d := by linarith [add_one_le_exp d]
  have hrat : h/r ≤ exp ((A-K)*d) := by
    rw [div_eq_mul_inv]
    apply (mul_le_mul_of_nonneg_left hri hpos.le).trans_eq
    dsimp [h]; rw [← exp_add]; congr 1; ring
  have hsmall : h/r ≤ 1/2 := by
    apply hrat.trans
    rw [one_div,← inv_inv (exp _),← exp_neg]
    apply inv_anti₀ (by norm_num)
    apply h2.trans (exp_le_exp.mpr ?_)
    nlinarith [mul_le_mul_of_nonneg_right hK hd0,mul_le_mul_of_nonneg_right hA hd0]
  have h2p := pow_exp_bound (by norm_num) hd0 h2 (le_refl p)
  have hr2 : 2/r ≤ exp ((A+1)*d) := by
    rw [div_eq_mul_inv,add_mul,one_mul,exp_add,mul_comm (exp _)]
    exact mul_le_mul h2 hri (inv_pos.mpr hr).le (exp_pos _).le
  have hterm := pow_exp_bound (by positivity : 0≤2/r) (by positivity : 0≤(A+1)*d) hr2 hq
  have hratp : (h/r)^p ≤ exp (((A-K)*d)*p) := by
    apply (pow_le_pow_left₀ (div_nonneg hpos.le hr.le) hrat _).trans_eq
    rw [← exp_nat_mul]; congr 1; ring
  have hden : (1-h/r)⁻¹ ≤ exp d := by
    apply le_trans _ h2
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by linarith : 0<1-h/r)).2
    linarith
  have hnum := mul_le_mul (mul_le_mul hterm hB' hB (exp_pos _).le) hratp
    (pow_nonneg (div_nonneg hpos.le hr.le) _) (by positivity)
  have hfrac := mul_le_mul hnum hden (inv_pos.mpr (by linarith : 0<1-h/r)).le (by positivity)
  have hn : 0 ≤ (2/r)^q*B*(h/r)^p*(1-h/r)⁻¹ := mul_nonneg (by positivity) (inv_pos.mpr (by linarith)).le
  change 0<s ∧ (p:ℝ)*s<r ∧ _ ∧ _
  refine ⟨hs,by rw [hps]; exact (div_lt_one hr).1 (by linarith),?_,?_⟩
  · change W*(2^p*(((2/r)^q*B)*(p*s/r)^p/(1-p*s/r))) ≤ _
    rw [hps,div_eq_mul_inv (a:=(_ : ℝ)) (b:=1-h/r)]
    apply (mul_le_mul hW' (mul_le_mul h2p hfrac hn (exp_pos _).le)
      (mul_nonneg (by positivity) hn) (exp_pos _).le).trans
    simp only [← exp_add]; apply exp_le_exp.mpr
    have hK' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hd0) hp0.le
    have hdP := mul_le_mul_of_nonneg_left hpr hd0
    have hadP := mul_le_mul_of_nonneg_left hpr (mul_nonneg hA0 hd0)
    nlinarith only [hK',hdP,hadP,mul_nonneg hd0 hp0.le,mul_nonneg (mul_nonneg hA0 hd0) hp0.le]
  · have h2s : 2/s ≤ exp ((1+A+K)*d) := by
      have eq' : 2/s = (2*p)*exp (K*d) := by
        dsimp [s,h]; rw [exp_neg]; field_simp
      rw [eq',show (1+A+K)*d=d+(A*d)+K*d by ring,exp_add,exp_add]
      exact mul_le_mul_of_nonneg_right (mul_le_mul h2 hp' hp0.le (exp_pos _).le) (exp_pos _).le
    have hk0 : 0≤K := by linarith
    have hsp := pow_exp_bound (div_nonneg (by norm_num) hs.le) (by positivity) h2s hq
    change W*(2^p*(2/s)^q) ≤ _
    apply (mul_le_mul hW' (mul_le_mul h2p hsp (by positivity) (exp_pos _).le)
      (by positivity) (exp_pos _).le).trans_eq
    simp only [← exp_add]; congr 1; ring
end PredictiveMemory.LowerFamily
