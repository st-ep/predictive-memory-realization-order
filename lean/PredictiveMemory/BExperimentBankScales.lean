import PredictiveMemory.BExperimentBankPacking
import PredictiveMemory.CubicExponents
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The explicit tree attains the required count at all sufficiently large
integer scales, with exactly one logarithmic loss per generation. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace PredictiveMemory.CubicExperiment.Packing

def margin (N : ℕ) : ℝ := (log (N:ℝ))^4
def width {a : ℝ} (s : Scales a) (N j : ℕ) : ℝ := (N:ℝ)^(-(s.widthExponent j))

private theorem margin_le_power {e C : ℝ} (he : 0 < e) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, C*margin N ≤ (N:ℝ)^e := by
  have h := (isLittleO_log_rpow_rpow_atTop 4 he).bound (inv_pos.mpr hC)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop 2] with N hn hN
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) := by linarith
  have hl := Real.log_nonneg (show (1:ℝ) ≤ N by linarith)
  simp only [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg hp.le _),abs_of_nonneg (rpow_nonneg hl _)] at hn
  rw [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast] at hn
  unfold margin
  simpa [mul_assoc,hC.ne'] using mul_le_mul_of_nonneg_left hn hC.le

theorem fit_eventually {target root : ℝ} (s : Scales target) (hr : 0 < root) :
    ∀ᶠ N : ℕ in atTop, ∀ j ≤ s.k,
      2 ≤ available root (width s N) j/(40*margin N*width s N j) := by
  have hsingle (j : Fin (s.k+1)) : ∀ᶠ N : ℕ in atTop,
      2 ≤ available root (width s N) j.val/(40*margin N*width s N j.val) := by
    obtain ⟨j,hj⟩ := j
    cases j with
    | zero =>
      filter_upwards [margin_le_power (e:=1) (C:=80/root) (by norm_num) (by positivity),
        eventually_ge_atTop 2] with N h hN
      have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
      have hp : 0 < (N:ℝ) := by linarith
      have hm : 0 < margin N := pow_pos (log_pos (by linarith)) _
      simp only [available,width,s.first_width,rpow_neg hp.le,rpow_one] at *
      apply (le_div_iff₀ (by positivity)).mpr
      field_simp at h ⊢
      linarith
    | succ j =>
      have hj' : j < s.k := by omega
      have heg := sub_pos.mpr (s.widths j hj').1
      filter_upwards [margin_le_power (C:=160) heg (by norm_num),eventually_ge_atTop 2] with N h hN
      have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
      have hp : 0 < (N:ℝ) := by linarith
      have hm : 0 < margin N := pow_pos (log_pos (by linarith)) _
      have hp' : 0 < width s N (j+1) := rpow_pos_of_pos hp _
      have hclear : (N:ℝ)^(s.widthExponent (j+1)-s.widthExponent j)*width s N (j+1) = width s N j := by
        simp only [width,← rpow_add hp]
        congr 1; ring
      change 2 ≤ (width s N j/2)/(40*margin N*width s N (j+1))
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right h hp'.le,hclear]
  filter_upwards [Filter.eventually_all.mpr hsingle] with N h j hj
  exact h ⟨j,Nat.lt_succ_of_le hj⟩

/-- The exact leaf count grows at least as N to the finest width exponent
divided by (log N)^(4(k+1)). -/
theorem leaves_eventually {target root : ℝ} (s : Scales target) (hr : 0 < root) :
    ∀ᶠ N : ℕ in atTop,
      (root/(80^(s.k+1)*2^s.k))*(N:ℝ)^(s.widthExponent s.k)/(log (N:ℝ))^(4*(s.k+1)) ≤
        count root (margin N) (width s N) s.k := by
  filter_upwards [fit_eventually s hr,eventually_ge_atTop 2] with N h hN
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) := by linarith
  have hl : 0 < log (N:ℝ) := log_pos (by linarith)
  have hpos (j) : 0 < width s N j := rpow_pos_of_pos hp _
  apply le_trans _ (count_lower hr (pow_pos hl 4) hpos _ h)
  apply le_of_eq
  change _ = root / ((80 * (log (N:ℝ))^4)^(s.k+1)*2^s.k*((N:ℝ)^(-(s.widthExponent s.k))))
  rw [mul_pow,← pow_mul,rpow_neg hp.le]
  field_simp

end PredictiveMemory.CubicExperiment.Packing
