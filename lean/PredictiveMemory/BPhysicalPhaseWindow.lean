import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-! The short-interval phase polynomial in Appendix I. A trigonometric
polynomial in the terminal displacement detects a boundary layer of width
proportional to the reciprocal square of its degree. -/

noncomputable section
open Real Finset Polynomial Polynomial.Chebyshev
namespace PredictiveMemory.BPhysical.PhaseWindow

def average (m : ℕ) : ℝ[X] := C ((m:ℝ)⁻¹) * ∑ j ∈ range m, T ℝ (j:ℤ)
def discriminator (m : ℕ) : ℝ[X] := (average m)^2

theorem discriminator_degree (m : ℕ) : (discriminator m).natDegree ≤ 2*m := by
  have h (j : ℕ) (hj : j ∈ range m) : (T ℝ (j:ℤ)).natDegree ≤ m := by
    simpa [natDegree_T] using (mem_range.mp hj).le
  have H : (average m).natDegree ≤ m := by
    apply natDegree_mul_le.trans
    simpa using Polynomial.natDegree_sum_le_of_forall_le _ _ h
  rw [discriminator,natDegree_pow]
  omega

private def geom (m : ℕ) (z : ℂ) : ℂ := ∑ j ∈ range m, z^j

private theorem geom_bound (m : ℕ) {z : ℂ} (hz : ‖z‖ = 1) : ‖geom m z‖ ≤ m := by
  have h := norm_sum_le (range m) (fun j => z^j)
  simpa only [geom,norm_pow,hz,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] using h

private theorem geom_far (m : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖geom m z‖*‖z-1‖ ≤ 2 := by
  rw [← norm_mul,geom,geom_sum_mul]
  exact (norm_sub_le ..).trans (by simp [hz]; norm_num)

private theorem geom_near (m : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖geom m z - (m:ℂ)‖ ≤ (m:ℝ)*(m*‖z-1‖) := by
  have h (j : ℕ) (hj : j ∈ range m) : ‖z^j-1‖ ≤ m*‖z-1‖ := by
    rw [← geom_sum_mul z j,norm_mul]
    exact mul_le_mul_of_nonneg_right ((geom_bound j hz).trans (by exact_mod_cast (mem_range.mp hj).le)) (norm_nonneg _)
  have he : geom m z - (m:ℂ) = ∑ j ∈ range m, (z^j-1) := by simp [geom,sum_sub_distrib]
  rw [he]
  apply (norm_sum_le ..).trans
  simpa using sum_le_sum h

private theorem average_eq (m : ℕ) {x : ℝ} (hL : -1 ≤ x) (hR : x ≤ 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z-1‖ = sqrt (2*(1-x)) ∧ (average m).eval x = (geom m z).re/m := by
  let θ := arccos x
  let z := Complex.exp ((θ:ℂ)*Complex.I)
  have he : cos θ = x := cos_arccos hL hR
  have hn : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hRe : z.re = x := (Complex.exp_ofReal_mul_I_re θ).trans he
  have hdist := Complex.norm_sub_one_sq_eq_of_norm_eq_one hn
  rw [hRe] at hdist
  refine ⟨z,hn,?_,?_⟩
  · rw [← hdist,sqrt_sq (norm_nonneg _)]
  · rw [average,eval_mul,eval_C,eval_finset_sum,geom,Complex.re_sum]
    rw [div_eq_inv_mul]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [← he,T_real_cos]
    change _ = (Complex.exp ((θ:ℂ)*Complex.I)^j).re
    rw [← Complex.exp_nat_mul,← mul_assoc,← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.exp_ofReal_mul_I_re]
    norm_cast

theorem discriminator_range {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hL : -1 ≤ x) (hR : x ≤ 1) :
    0 ≤ (discriminator m).eval x ∧ (discriminator m).eval x ≤ 1 := by
  obtain ⟨z,hz,_,hA⟩ := average_eq m hL hR
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h : |(average m).eval x| ≤ 1 := by
    rw [hA,abs_div,abs_of_pos hm',div_le_one hm']
    exact (Complex.abs_re_le_norm _).trans (geom_bound m hz)
  rw [discriminator,eval_pow]
  exact ⟨sq_nonneg _,by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2⟩

theorem discriminator_near {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hL : -1 ≤ x) (hR : x ≤ 1)
    (hclose : (m:ℝ)*sqrt (2*(1-x)) ≤ 1/32) : 15/16 ≤ (discriminator m).eval x := by
  obtain ⟨z,hz,hD,hA⟩ := average_eq m hL hR
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn := (Complex.abs_re_le_norm _).trans (geom_near m hz)
  rw [Complex.sub_re,Complex.natCast_re,hD] at hn
  have h1 := (abs_le.mp hn).1
  have h2 : 31/32 ≤ (geom m z).re/m := (le_div_iff₀ hm').mpr (by
    nlinarith [mul_le_mul_of_nonneg_left hclose hm'.le])
  rw [discriminator,eval_pow,hA]
  nlinarith [sq_nonneg ((geom m z).re/m-31/32)]

theorem discriminator_far {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hL : -1 ≤ x) (hR : x ≤ 1)
    (hfar : 8 ≤ (m:ℝ)*sqrt (2*(1-x))) : (discriminator m).eval x ≤ 1/16 := by
  obtain ⟨z,hz,hD,hA⟩ := average_eq m hL hR
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hd := geom_far m hz
  rw [← hD] at hfar
  have h1 : |(geom m z).re| / m ≤ 1/4 := by
    apply (div_le_iff₀ hm').mpr
    have h2 := mul_le_mul_of_nonneg_left hfar (norm_nonneg (geom m z))
    have h3 := mul_le_mul_of_nonneg_left hd hm'.le
    nlinarith [Complex.abs_re_le_norm (geom m z)]
  rw [discriminator,eval_pow,hA,← sq_abs,abs_div,abs_of_pos hm']
  exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (by norm_num)

private def binTerm (n k : ℕ) (x : ℝ) : ℝ := x^k*(1-x)^(n-k)*n.choose k

/-- Majority amplification is a polynomial of linear degree in the
logarithm of the required off-window suppression. -/
def boost (j : ℕ) : ℝ[X] :=
  ∑ k ∈ range (2*j+2), if j < k then X^k*(1-X)^(2*j+1-k)*C (((2*j+1).choose k:ℕ):ℝ) else 0

theorem boost_degree (j : ℕ) : (boost j).natDegree ≤ 2*j+1 := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk' : k ≤ 2*j+1 := by have := mem_range.mp hk; omega
  split
  · apply natDegree_mul_le.trans
    simp only [natDegree_C,add_zero]
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow,natDegree_pow]
    have h : (1-X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le ..).trans (by simp)
    have h' := Nat.mul_le_mul_left (2*j+1-k) h
    omega
  · simp

private theorem boost_eval (j : ℕ) (x : ℝ) : (boost j).eval x =
    ∑ k ∈ range (2*j+2), if j < k then binTerm (2*j+1) k x else 0 := by
  simp only [boost,eval_finset_sum]
  apply sum_congr rfl
  intro k _
  split <;> simp [binTerm]

private theorem bin_sum (n : ℕ) (x : ℝ) : ∑ k ∈ range (n+1), binTerm n k x = 1 := by
  simpa [binTerm] using (add_pow x (1-x) n).symm

private theorem bin_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (n k : ℕ) : 0 ≤ binTerm n k x := by
  unfold binTerm
  exact mul_nonneg (mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.mpr h1) _)) (Nat.cast_nonneg _)

theorem boost_range (j : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ (boost j).eval x ∧ (boost j).eval x ≤ 1 := by
  rw [boost_eval]
  constructor
  · exact sum_nonneg fun k _ => by split <;> simp [bin_nonneg h0 h1]
  · rw [← bin_sum (2*j+1) x]
    apply sum_le_sum
    intro k _
    split <;> simp [bin_nonneg h0 h1]

private theorem grouped_small (j : ℕ) (terms : ℕ → ℝ)
    (h : ∀ k ∈ range (2*j+2), terms k ≤ (1/16:ℝ)^(j+1)*((2*j+1).choose k)) :
    ∑ k ∈ range (2*j+2), terms k ≤ (1/4:ℝ)^j := by
  apply (sum_le_sum h).trans
  rw [← mul_sum]
  have hc : (∑ k ∈ range (2*j+2), (((2*j+1).choose k:ℕ):ℝ)) = (2:ℝ)^(2*j+1) := by
    exact_mod_cast Nat.sum_range_choose (2*j+1)
  rw [hc,pow_succ,pow_succ,pow_mul]
  calc
    _ = ((1/16:ℝ)*2^2)^j*(1/8) := by rw [mul_pow]; ring
    _ ≤ _ := by norm_num

theorem boost_low (j : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/16) :
    (boost j).eval x ≤ (1/4:ℝ)^j := by
  rw [boost_eval]
  apply grouped_small
  intro k _
  split
  · rename_i hk
    have hp := (pow_le_pow_left₀ h0 h1 k).trans (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num) hk)
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (pow_nonneg h0 _) (pow_le_one₀
      (by linarith : 0 ≤ 1-x) (by linarith))).trans hp) (Nat.cast_nonneg _)
  · positivity

theorem boost_high (j : ℕ) {x : ℝ} (h0 : 15/16 ≤ x) (h1 : x ≤ 1) :
    1-(boost j).eval x ≤ (1/4:ℝ)^j := by
  rw [boost_eval]
  nth_rw 1 [← bin_sum (2*j+1) x]
  rw [← sum_sub_distrib]
  apply grouped_small
  intro k _
  split
  · rw [sub_self]; positivity
  · rename_i hk
    rw [sub_zero]
    have he : j+1 ≤ 2*j+1-k := by omega
    have hp := (pow_le_pow_left₀ (sub_nonneg.mpr h1) (by linarith : 1-x ≤ 1/16) (2*j+1-k)).trans
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num) he)
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (pow_nonneg (sub_nonneg.mpr h1) _)
      (pow_le_one₀ (by linarith : 0 ≤ x) h1)).trans hp) (Nat.cast_nonneg _)

end PredictiveMemory.BPhysical.PhaseWindow
