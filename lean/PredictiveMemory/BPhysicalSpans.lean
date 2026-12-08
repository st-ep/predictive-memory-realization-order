import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! The five span regimes in the all-history comparison in cubic-physical.tex.
Errors are charged before expansion into monomials or physical poles. -/

noncomputable section
open Real Filter
open scoped NNReal
namespace PredictiveMemory.BPhysical

/-- One pair of spans in a leaf integral with all its internal labels fixed. -/
structure SpanPoint where
  writeLength : ℝ≥0
  readLength : ℝ≥0
  Ew : ℝ
  Er : ℝ
  spatial : ℝ
  polynomial : ℝ
  returnTest : ℝ
  localized : Prop

namespace SpanPoint

def delta (x : SpanPoint) : ℝ := x.writeLength + (x.readLength : ℝ)
def longest (x : SpanPoint) : ℝ := max (x.writeLength : ℝ) x.readLength

/-- Remove the common exponential envelope reserved for the final integration. -/
def weight (x : SpanPoint) : ℝ := exp (x.delta/2) * (x.Ew*x.Er)

/-- Bounds on individual factors from the time-kernel, return-detector and
spatial estimates. `a` dominates spatial growth and signed test growth on the
bounded horizon. `b` is below all three stronger suppressions (off lane,
detected return, and long span). -/
structure FactorBounds (x : SpanPoint) (N τ T₀ a b δ : ℝ) : Prop where
  kernel : |x.weight| ≤ exp (-x.delta/2)
  fixed_lag : τ ≤ x.longest → |x.weight| ≤ δ
  long_kernel : T₀ < x.longest → |x.weight| ≤ exp (-b)
  short_pos : x.longest < τ → 0 ≤ x.weight
  spatial_abs : |x.spatial| ≤ 1
  polynomial_abs : |x.polynomial| ≤ exp a
  missed_spatial : ¬x.localized → |x.spatial| ≤ exp (-b)
  missed_polynomial : ¬x.localized → |x.polynomial| ≤ exp (a-b)
  short_approx : x.localized → x.longest < τ → |x.polynomial-x.spatial| ≤ δ
  raw_test : |x.returnTest| ≤ exp (N+x.delta/8)
  bounded_test : x.longest ≤ N^2 → |x.returnTest| ≤ exp a
  short_test : x.localized → x.longest < τ → |x.returnTest-1| ≤ exp (-b)
  return_error : x.localized → τ ≤ x.longest → x.longest ≤ T₀ → |x.returnTest| ≤ exp (-b)

/-- The one-span kernel estimates imply all four bounds on the joint
time weight. Only the longer span pays a fixed-lag or terminal suppression. -/
theorem kernel_bounds {E : ℝ → ℝ} {τ T₀ b δ : ℝ} (hδ : 0 ≤ δ)
    (hE : ∀ z, 0 ≤ z → |E z| ≤ exp (-z))
    (hfixed : ∀ z, 0 ≤ z → τ ≤ z → |E z| ≤ δ*exp (-z/2))
    (hlong : ∀ z, 0 ≤ z → T₀ < z → |E z| ≤ exp (-b)*exp (-z/2))
    (hshort : ∀ z, 0 ≤ z → z < τ → 0 ≤ E z)
    (x : SpanPoint) (hw : x.Ew = E x.writeLength) (hr : x.Er = E x.readLength) :
    |x.weight| ≤ exp (-x.delta/2) ∧ (τ ≤ x.longest → |x.weight| ≤ δ) ∧
      (T₀ < x.longest → |x.weight| ≤ exp (-b)) ∧ (x.longest < τ → 0 ≤ x.weight) := by
  have half (z : ℝ) (hz : 0 ≤ z) : |E z| ≤ exp (-z/2) :=
    (hE z hz).trans (exp_le_exp.mpr (by linarith))
  have hp : |x.weight| = exp (x.delta/2)*(|E x.writeLength| * |E x.readLength|) := by
    rw [weight,hw,hr,abs_mul,abs_mul,abs_of_pos (exp_pos _)]
  have prodw {v w : ℝ} (hv : |E x.writeLength| ≤ v*exp (-(x.writeLength:ℝ)/2))
      (hw' : |E x.readLength| ≤ w*exp (-(x.readLength:ℝ)/2)) (hv₀ : 0 ≤ v) :
      |x.weight| ≤ v*w := by
    rw [hp]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul hv hw' (abs_nonneg _) (mul_nonneg hv₀ (exp_pos _).le)) (exp_pos _).le).trans_eq
    calc
      _ = (v*w)*exp (x.delta/2 - (x.writeLength:ℝ)/2 - (x.readLength:ℝ)/2) := by
        rw [sub_eq_add_neg,sub_eq_add_neg,exp_add,exp_add]
        simp only [neg_div]
        ring
      _ = _ := by rw [show x.delta/2 - (x.writeLength:ℝ)/2 - (x.readLength:ℝ)/2 = 0 by unfold delta; ring,exp_zero,mul_one]
  have single {v : ℝ} (hv : 0 ≤ v)
      (h : |E x.writeLength| ≤ v*exp (-(x.writeLength:ℝ)/2) ∨ |E x.readLength| ≤ v*exp (-(x.readLength:ℝ)/2)) :
      |x.weight| ≤ v := by
    rcases h with h | h
    · simpa using prodw h (w:=1) (by simpa using half _ x.readLength.coe_nonneg) hv
    · simpa using prodw (v:=1) (by simpa using half _ x.writeLength.coe_nonneg) h zero_le_one
  refine ⟨?_,?_,?_,?_⟩
  · rw [hp]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul (hE _ x.writeLength.coe_nonneg)
      (hE _ x.readLength.coe_nonneg) (abs_nonneg _) (exp_pos _).le) (exp_pos _).le).trans_eq
    rw [← exp_add, ← exp_add]
    congr 1
    unfold delta
    ring
  · intro h
    apply single hδ
    rcases le_max_iff.mp h with hl | hl
    · exact Or.inl (hfixed _ x.writeLength.coe_nonneg hl)
    · exact Or.inr (hfixed _ x.readLength.coe_nonneg hl)
  · intro h
    apply single (exp_pos _).le
    rcases lt_max_iff.mp h with hl | hl
    · exact Or.inl (hlong _ x.writeLength.coe_nonneg hl)
    · exact Or.inr (hlong _ x.readLength.coe_nonneg hl)
  · intro h
    rw [weight,hw,hr]
    exact mul_nonneg (exp_pos _).le (mul_nonneg (hshort _ x.writeLength.coe_nonneg (max_lt_iff.mp h).1)
      (hshort _ x.readLength.coe_nonneg (max_lt_iff.mp h).2))

private theorem masked_error (x : SpanPoint) {N τ T₀ a b δ : ℝ} (h : x.FactorBounds N τ T₀ a b δ)
    (ha : 0 ≤ a) (haN : a ≤ N) (hτ : τ ≤ N^2)
    (hab : exp (2*a-b) ≤ δ) (hfar : exp (2*N-3*N^2/8) ≤ δ) :
    |x.weight*x.returnTest*x.polynomial - |x.weight| * x.spatial| ≤ 2*δ := by
  have hΔ : 0 ≤ x.delta := add_nonneg x.writeLength.coe_nonneg x.readLength.coe_nonneg
  have hmax : x.longest ≤ x.delta := max_le
    (le_add_of_nonneg_right x.readLength.coe_nonneg) (le_add_of_nonneg_left x.writeLength.coe_nonneg)
  have hw : |x.weight| ≤ 1 := h.kernel.trans (Real.exp_le_one_iff.mpr (by linarith))
  have hb : exp (-b) ≤ δ := (Real.exp_le_exp.mpr (by linarith : -b ≤ 2*a-b)).trans hab
  have close (hp : |x.weight*x.returnTest*x.polynomial| ≤ δ)
      (hs : |(|x.weight| * x.spatial)| ≤ δ) :
      |x.weight*x.returnTest*x.polynomial - |x.weight| * x.spatial| ≤ 2*δ :=
    (abs_sub _ _).trans (by linarith)
  have ideal_fixed (hl : τ ≤ x.longest) : |(|x.weight| * x.spatial)| ≤ δ := by
    rw [abs_mul,abs_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) h.spatial_abs).trans (h.fixed_lag hl)
  have test_bound (z₁ z₂ z₃ : ℝ) (h₁ : |x.weight| ≤ exp z₁)
      (h₂ : |x.returnTest| ≤ exp z₂) (h₃ : |x.polynomial| ≤ exp z₃) :
      |x.weight*x.returnTest*x.polynomial| ≤ exp (z₁+z₂+z₃) := by
    rw [abs_mul,abs_mul,exp_add,exp_add]
    exact mul_le_mul (mul_le_mul h₁ h₂ (abs_nonneg _) (exp_pos _).le) h₃
      (abs_nonneg _) (mul_nonneg (exp_pos _).le (exp_pos _).le)
  by_cases hbig : N^2 < x.longest
  · apply close _ (ideal_fixed (hτ.trans hbig.le))
    have hbound := test_bound _ _ _ h.kernel h.raw_test h.polynomial_abs
    exact hbound.trans ((exp_le_exp.mpr (show -x.delta/2+(N+x.delta/8)+a ≤ 2*N-3*N^2/8 by linarith)).trans hfar)
  have hcut := le_of_not_gt hbig
  have h0 : |x.weight| ≤ exp 0 := by simpa using hw
  by_cases hloc : x.localized
  · by_cases hshort : x.longest < τ
    · rw [abs_of_nonneg (h.short_pos hshort)]
      rw [show x.weight*x.returnTest*x.polynomial-x.weight*x.spatial =
        x.weight*((x.returnTest-1)*x.polynomial+(x.polynomial-x.spatial)) by ring,abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) hw).trans
      apply (abs_add_le ..).trans
      have herr : |(x.returnTest-1)*x.polynomial| ≤ δ := by
        rw [abs_mul]
        apply (mul_le_mul (h.short_test hloc hshort) h.polynomial_abs (abs_nonneg _) (exp_pos _).le).trans
        rw [← exp_add]
        exact (exp_le_exp.mpr (by linarith : -b+a ≤2*a-b)).trans hab
      linarith [h.short_approx hloc hshort]
    have hlong := le_of_not_gt hshort
    apply close _ (ideal_fixed hlong)
    by_cases hmid : x.longest ≤ T₀
    · have hbound := test_bound _ _ _ h0 (h.return_error hloc hlong hmid) h.polynomial_abs
      exact hbound.trans ((exp_le_exp.mpr (show 0+ -b+a ≤ 2*a-b by linarith)).trans hab)
    · have hbound := test_bound _ _ _ (h.long_kernel (lt_of_not_ge hmid)) (h.bounded_test hcut) h.polynomial_abs
      exact hbound.trans ((exp_le_exp.mpr (show -b+a+a ≤ 2*a-b by linarith)).trans hab)
  · apply close
    · have hbound := test_bound _ _ _ h0 (h.bounded_test hcut) (h.missed_polynomial hloc)
      exact hbound.trans ((exp_le_exp.mpr (show 0+a+(a-b) ≤ 2*a-b by linarith)).trans hab)
    · rw [abs_mul,abs_abs]
      exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans ((h.missed_spatial hloc).trans hb)

private theorem power_absorption {r s A : ℝ} (hrs : r < s) (hs : 0 < s) (hA : 0 < A) :
    ∀ᶠ N : ℝ in atTop, exp (2*N^r - N^s) ≤ N^(-A) ∧ exp (2*N-3*N^2/8) ≤ N^(-A) := by
  have hsep := (tendsto_rpow_atTop (sub_pos.mpr hrs)).eventually_ge_atTop (4 : ℝ)
  have hlog := (isLittleO_log_rpow_atTop hs).def (show 0 < 1/(2*A) by positivity)
  filter_upwards [hsep,hlog,eventually_gt_atTop (1 : ℝ),eventually_ge_atTop (8*(A+2))] with N hsN hl hN hlN
  have hn := zero_lt_one.trans hN
  have hL := Real.log_pos hN
  change ‖log N‖ ≤ (1/(2*A)) * ‖N^s‖ at hl
  rw [Real.norm_of_nonneg hL.le,Real.norm_of_nonneg (Real.rpow_nonneg hn.le _)] at hl
  have h₁ := mul_le_mul_of_nonneg_left hsN (Real.rpow_nonneg hn.le r)
  rw [← Real.rpow_add hn,add_sub_cancel] at h₁
  have h₂ := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*A)
  rw [← mul_assoc, mul_one_div_cancel (by positivity : 2*A ≠ 0),one_mul] at h₂
  rw [Real.rpow_def_of_pos hn (-A)]
  constructor <;> apply exp_le_exp.mpr
  · linarith
  · have hlogN := Real.log_le_sub_one_of_pos hn
    nlinarith only [mul_le_mul_of_nonneg_left hlN hn.le, mul_le_mul_of_nonneg_left hlogN hA.le, hA]

/-- The five comparisons leave a uniform integrable envelope before summing
over leaves or integrating any of the internal labels. The threshold depends
only on the exponents and requested accuracy power. -/
theorem all_span_comparison {r s A : ℝ} (hr : 0 < r) (hrs : r < s) (hs : s < 1) (hA : 0 < A) :
    ∀ᶠ N : ℝ in atTop, ∀ (x : SpanPoint) (τ T₀ : ℝ), τ ≤ N^2 →
      x.FactorBounds N τ T₀ (N^r) (N^s) (N^(-(A+1))) →
      |x.Ew*x.Er*x.returnTest*x.polynomial - |x.Ew| * |x.Er| * x.spatial| ≤
        N^(-A)*exp (-x.delta/2) := by
  filter_upwards [power_absorption hrs (hr.trans hrs) (by linarith : 0 < A+1),eventually_ge_atTop (2:ℝ)]
    with N hpow hN
  intro x τ T₀ hτ h
  have hn : 0 < N := by linarith
  have haN : N^r ≤ N := by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ N) (hrs.trans hs).le
  have herr := masked_error x h (Real.rpow_nonneg hn.le _) haN hτ hpow.1 hpow.2
  have hcost : 2*N^(-(A+1)) ≤ N^(-A) := by
    rw [show -(A+1) = -A-1 by ring,Real.rpow_sub hn,Real.rpow_one]
    rw [mul_div_assoc', div_le_iff₀ hn]
    exact mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hn.le _) |>.trans_eq (mul_comm ..)
  have hId :
      exp (x.delta/2) * |x.Ew*x.Er*x.returnTest*x.polynomial - |x.Ew| * |x.Er| * x.spatial| =
      |x.weight*x.returnTest*x.polynomial - |x.weight| * x.spatial| := by
    unfold weight
    rw [abs_mul (exp _) _,abs_of_pos (exp_pos _),abs_mul x.Ew x.Er]
    conv_lhs => lhs; rw [← abs_of_pos (exp_pos _)]
    rw [← abs_mul]
    congr 1
    ring
  have ht := (hId.le.trans herr).trans hcost
  rw [show -x.delta/2 = -(x.delta/2) by ring,Real.exp_neg,← div_eq_mul_inv]
  exact (le_div_iff₀ (exp_pos _)).mpr ((mul_comm ..).le.trans ht)

end SpanPoint
end PredictiveMemory.BPhysical
