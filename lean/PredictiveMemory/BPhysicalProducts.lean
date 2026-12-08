import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-! Error from replacing the independent integrals at the internal labels by
exponential differences before the four time kernels are expanded. -/

noncomputable section
open Real
open scoped BigOperators
namespace PredictiveMemory.BPhysical

def expDifference (θ I : ℝ) : ℝ := (exp (θ*I) - 1) / θ

private theorem exp_remainder_one (x : ℝ) : |exp x-1| ≤ |x| * exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 1
  simpa [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,Real.norm_eq_abs] using h

private theorem exp_remainder_two (x : ℝ) :
    |exp x - (1+x)| ≤ |x|^2 * exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 2
  norm_num [Finset.sum_range_succ] at h
  have hx : 1+(x : ℂ) = ((1+x : ℝ) : ℂ) := by simp
  simpa only [← Complex.ofReal_exp,hx,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    sq_abs] using h

theorem expDifference_abs {θ : ℝ} (hθ : 0 < θ) (I : ℝ) :
    |expDifference θ I| ≤ |I| * exp (θ*|I|) := by
  rw [expDifference, abs_div,abs_of_pos hθ]
  apply (div_le_iff₀ hθ).mpr
  have h := exp_remainder_one (θ*I)
  rw [abs_mul,abs_of_pos hθ] at h
  linarith

/-- A factor of one in the Taylor remainder suffices for the manuscript's
fixed power of accuracy. This estimate applies to arbitrarily long spans. -/
theorem expDifference_error {θ : ℝ} (hθ : 0 < θ) (I : ℝ) :
    |expDifference θ I - I| ≤ θ*|I|^2*exp (θ*|I|) := by
  rw [expDifference,div_sub' hθ.ne',abs_div,abs_of_pos hθ]
  apply (div_le_iff₀ hθ).mpr
  have h := exp_remainder_two (θ*I)
  rw [abs_mul,abs_of_pos hθ,← sub_sub] at h
  nlinarith only [h]

/-- The error of replacing a product, with one charge for each internal
label. All individual factors are allowed the same growth bound `M`. -/
private theorem product_error {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    {M E : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E) (hf : ∀ i, |f i| ≤ M) (hg : ∀ i, |g i| ≤ M)
    (he : ∀ i, |f i-g i| ≤ E*M) :
    |(∏ i ∈ s,f i) - ∏ i ∈ s,g i| ≤ s.card * E * M^s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi]
    set P := ∏ j ∈ s, f j
    set Q := ∏ j ∈ s, g j
    have hP : |P| ≤ M^s.card := by
      rw [show |P| = ∏ j ∈ s, |f j| from Finset.abs_prod ..]
      simpa using Finset.prod_le_prod (s:=s) (fun j _ => abs_nonneg (f j)) (fun j _ => hf j)
    rw [show f i*P-g i*Q = (f i-g i)*P + g i*(P-Q) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,Nat.cast_add_one,pow_succ]
    have hfirst := mul_le_mul (he i) hP (abs_nonneg P) (mul_nonneg hE hM)
    have hrest := mul_le_mul (hg i) ih (abs_nonneg (P-Q)) hM
    linarith

/-- Appendix I, the product estimate with `p = 4k−2`. The factor multiplying
the inverse exponential in the kernel is polynomial in the sum of span
lengths. The argument (and the bound) is independent of the integration order. -/
theorem expDifference_product_error {p : ℕ} (I : Fin p → ℝ) {Δ θ : ℝ}
    (hΔ : 0 ≤ Δ) (hθ : 0 < θ) (hI : ∀ i, |I i| ≤ Δ) :
    |(∏ i, expDifference θ (I i)) - ∏ i, I i| ≤
      p * θ * (1+Δ)^(p+1) * exp (p*θ*Δ) := by
  let M := (1+Δ) * exp (θ*Δ)
  have hΔM : Δ ≤ M := by
    have he := Real.one_le_exp (mul_nonneg hθ.le hΔ)
    exact (by linarith : Δ ≤ 1+Δ).trans (le_mul_of_one_le_right (by linarith) he)
  have bound (i : Fin p) : exp (θ*|I i|) ≤ exp (θ*Δ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hI i) hθ.le)
  have hf (i : Fin p) : |expDifference θ (I i)| ≤ M :=
    (expDifference_abs hθ _).trans (mul_le_mul (by linarith [hI i] : |I i| ≤ 1+Δ)
      (bound i) (exp_pos _).le (by linarith))
  have he (i : Fin p) : |expDifference θ (I i) - I i| ≤ (θ*(1+Δ))*M := by
    apply (expDifference_error hθ _).trans
    unfold M
    calc
      θ*|I i|^2*rexp (θ*|I i|) ≤ θ*(1+Δ)^2 * rexp (θ*Δ) := by
        gcongr
        · linarith [hI i]
        · exact hI i
      _ = _ := by ring
  have h := product_error Finset.univ _ _ (hΔ.trans hΔM) (mul_nonneg hθ.le (by linarith)) hf
    (fun i => (hI i).trans hΔM) he
  apply h.trans_eq
  simp only [Finset.card_univ,Fintype.card_fin,M,mul_pow,pow_succ,
    ← Real.exp_nat_mul]
  rw [mul_assoc (p : ℝ) θ Δ]
  ring

end PredictiveMemory.BPhysical
