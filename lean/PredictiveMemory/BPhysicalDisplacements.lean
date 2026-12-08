import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! The terminal displacement identity and the cost of a polynomial evaluated
at a negative displacement in Appendix I. -/

namespace PredictiveMemory.BPhysical
open Real

/-- Each label can be measured relative to the terminal address, independently
of the temporal order of the three labels. Here `s*` and `v*` are their
position and velocity, with suffixes `t`, `q`, `r` and `z`. -/
theorem terminal_displacement {c : ℝ} (hc : c ≠ 0)
    (st vt sq sr vr sz vz : ℝ) :
    (st - sz) - (st - sq) + (1 - 1/c) * ((st - sr) - (st - sz)) +
      (1/c) * (((st + c*vt) - (sr + c*vr)) - ((st + c*vt) - (sz + c*vz))) =
        sq - (sr + vr - vz) := by
  field_simp
  ring

/-- A label on the wrong side of the terminal address is paid for by the two
root tails and two velocity tails retained at those endpoints. -/
theorem negative_part_displacement {sq st vq vt xq xt v c : ℝ}
    (hx : xq ≤ xt) (hc : 0 ≤ c) :
    max 0 (sq + c*vq - (st + c*vt)) ≤
      |sq-xq| + |st-xt| + c*(|vq-v| + |vt-v|) := by
  apply max_le
  · positivity
  · have hs : sq-st ≤ |sq-xq| + |st-xt| := by
      linarith [le_abs_self (sq-xq),neg_le_abs (st-xt)]
    have hv : vq-vt ≤ |vq-v| + |vt-v| := by
      linarith [le_abs_self (vq-v),neg_le_abs (vt-v)]
    linarith [mul_le_mul_of_nonneg_left hv hc]

private theorem power_cost {A B x β : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hx : 0 ≤ x) (hβ : 1/2 < β) :
    A*x - B*x^(2*β) ≤ A*(A/B)^(2*β-1)⁻¹ := by
  have hp : 0 < 2*β-1 := by linarith
  by_cases small : x ≤ (A/B)^(2*β-1)⁻¹
  · nlinarith only [mul_le_mul_of_nonneg_left small hA.le, mul_nonneg hB.le (Real.rpow_nonneg hx (2*β))]
  · have hg := Real.rpow_le_rpow (Real.rpow_nonneg (div_pos hA hB).le _) (le_of_not_ge small) hp.le
    rw [Real.rpow_inv_rpow (div_pos hA hB).le hp.ne'] at hg
    have hxpos : 0 < x := (Real.rpow_pos_of_pos (div_pos hA hB) _).trans_le (le_of_not_ge small)
    have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hB).mp hg) hx
    have he : x^(2*β) = x^(2*β-1) * x := by
      calc
        _ = x^((2*β-1)+1) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hxpos, Real.rpow_one]
    rw [he]
    nlinarith only [hmul, mul_nonneg hA.le (Real.rpow_nonneg (div_pos hA hB).le (2*β-1)⁻¹)]

/-- Pointwise version of the supremum estimate. The polylogarithmic factor
from the velocity width `T/N` is explicit, and the bound holds for every
nonnegative endpoint deviation `b`. -/
theorem negative_displacement_cost {C c N T d β b : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hN : 0 < N) (hT : 0 < T) (hβ : 1/2 < β) (hb : 0 ≤ b) :
    C * N^d * Real.sqrt b - c * (N*b/T)^β ≤
      C * (C/c)^(2*β-1)⁻¹ * T^(β*(2*β-1)⁻¹) *
        N^((d-1/2)*β/(β-1/2)) := by
  let p := (2*β-1)⁻¹
  have hp : 2*β-1 ≠ 0 := by linarith
  have h := power_cost (A:=C*N^d) (B:=c*(N/T)^β) (x:=Real.sqrt b)
    (by positivity) (by positivity) (Real.sqrt_nonneg _) hβ
  have hs : (Real.sqrt b)^(2*β) = b^β := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hb, show (1/2 : ℝ)*(2*β)=β by ring]
  rw [hs, mul_assoc c, ← Real.mul_rpow (div_pos hN hT).le hb,
    show N/T*b = N*b/T by ring] at h
  apply h.trans_eq
  change C * N^d * ((C*N^d)/(c*(N/T)^β))^p = _
  rw [Real.div_rpow hN.le hT.le, show (C*N^d)/(c*(N^β/T^β)) =
    ((C/c) * T^β) * (N^d / N^β) by field_simp]
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_sub hN, ← Real.rpow_mul hT.le, ← Real.rpow_mul hN.le]
  calc
    _ = C * (C/c)^p * T^(β*p) * (N^d * N^((d-β)*p)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hN]
      congr 1
      unfold p
      congr 1
      rw [← div_eq_mul_inv]
      have hp₂ : β-1/2 = (2*β-1)/2 := by ring
      rw [hp₂, div_div_eq_mul_div, add_div' _ _ _ hp]
      congr 1
      ring

/-- With the actual width multiplier `T=(log N)^4`, every fixed positive
fraction of `N^e` absorbs the polynomial's adverse growth for sufficiently
large scales, uniformly over all endpoint deviations. -/
theorem negative_displacement_eventually {C c d β e : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hβ : 1/2 < β) (he : (d-1/2)*β/(β-1/2) < e) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ b : ℝ, 0 ≤ b →
      C*N^d*Real.sqrt b - c*(N*b/(Real.log N)^4)^β ≤ θ*N^e := by
  let p := (2*β-1)⁻¹
  let q := (d-1/2)*β/(β-1/2)
  let A := C*(C/c)^p
  have hA : 0 < A := by dsimp [A]; positivity
  have hsmall := (isLittleO_log_rpow_rpow_atTop (4*(β*p)) (sub_pos.mpr he)).def (div_pos hθ hA)
  filter_upwards [hsmall,Filter.eventually_gt_atTop (1 : ℝ)] with N hN hN1
  intro b hb
  have hN0 : 0 < N := zero_lt_one.trans hN1
  have hL := Real.log_pos hN1
  change ‖Real.log N ^ (4*(β*p))‖ ≤ (θ/A)*‖N^(e-q)‖ at hN
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),Real.norm_of_nonneg (Real.rpow_nonneg hN0.le _)] at hN
  have hx := negative_displacement_cost (d:=d) (T:=(Real.log N)^4) hC hc hN0 (by positivity) hβ hb
  change _ ≤ A*((Real.log N)^4)^ (β*p) * N^q at hx
  apply hx.trans
  rw [← Real.rpow_natCast (Real.log N) 4, ← Real.rpow_mul hL.le]
  norm_num only [Nat.cast_ofNat]
  calc
    _ ≤ A * ((θ/A) * N^(e-q)) * N^q := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hA.le) (Real.rpow_nonneg hN0.le _)
    _ = θ*(N^(e-q)*N^q) := by field_simp
    _ = _ := by rw [← Real.rpow_add hN0,sub_add_cancel]

end PredictiveMemory.BPhysical
