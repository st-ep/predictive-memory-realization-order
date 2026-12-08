import PredictiveMemory.BExperimentBankScales
import PredictiveMemory.CubicRateSize

/-! The actual floor in the bank dimension and the inverse-polynomial raw
score mass. Constants may depend on the fixed period and depth. -/
noncomputable section
open Real Set Filter
open scoped BigOperators
namespace PredictiveMemory.CubicExperiment.Packing

def widthCost {a : ℝ} (s : Scales a) :=
  s.widthExponent s.k + ∑ i : Fin s.k, 2*s.widthExponent i

theorem widthCost_nonneg {a : ℝ} (s : Scales a) : 0 ≤ widthCost s := by
  have hpos (i : ℕ) (hi : i ≤ s.k) : 0 < s.widthExponent i := by
    induction i with
    | zero => rw [s.first_width]; norm_num
    | succ j ih => exact (ih (by omega)).trans (s.widths j (by omega)).1
  exact add_nonneg (hpos _ le_rfl).le (Finset.sum_nonneg (fun i _ => by nlinarith [hpos i.val i.isLt.le]))

theorem raw_width_mass {a : ℝ} (s : Scales a) {N : ℕ} (hN : 0 < N) :
    width s N s.k * ∏ i : Fin s.k, (width s N i)^2 = (N:ℝ)^(-widthCost s) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  unfold width widthCost
  simp only [neg_add_rev,← Finset.sum_neg_distrib,Real.rpow_add hp,Real.rpow_sum_of_pos hp]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [← Real.rpow_mul_natCast hp.le]
  congr 1
  ring

theorem mass_digit_cost {a : ℝ} (s : Scales a) {N S : ℕ} (hN : 0 < N) (hS : 0 < S)
    {H : ℝ} (hH : 1 ≤ H) :
    (N:ℝ)^(-(2*widthCost s)) ≤ H*S*(width s N s.k * ∏ i : Fin s.k, (width s N i)^2)^2 := by
  rw [raw_width_mass s hN]
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [← Real.rpow_mul_natCast hp.le]
  have he : -(2*widthCost s) = (-widthCost s)*(2:ℝ) := by ring
  rw [he]
  have hS' : (1:ℝ) ≤ S := by exact_mod_cast hS
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hH hS') (rpow_nonneg hp.le _)

def passes (H P : ℝ) := ⌊H/(4*P)⌋₊

theorem passes_lower {H P : ℝ} (hP : 0 < P) (h : 8*P ≤ H) : H/(8*P) ≤ passes H P := by
  have H' : 2 ≤ H/(4*P) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have eqn : H/(8*P)=(H/(4*P))/2 := by ring
  rw [eqn]
  unfold passes
  linarith [Nat.lt_floor_add_one (H/(4*P))]

private theorem dim_div {J S : ℕ} (h : 8 ≤ J*S) : ((J*S:ℕ):ℝ)/8 ≤ (J*S/4:ℕ) := by
  have he : J*S ≤ 8*(J*S/4) := by omega
  have ht : ((J*S:ℕ):ℝ) ≤ 8*((J*S/4:ℕ):ℝ) := by exact_mod_cast he
  linarith

/-- At every sufficiently large scale, this is the dimension threshold of
the genuine polynomial-bin collision for the packed tree. -/
theorem dimension_eventually {a root c P : ℝ} (s : Scales a) (hr : 0 < root)
    (hc : 0 < c) (hP : 0 < P) :
    ∀ᶠ N : ℕ in atTop,
      let H := c*N
      let S := count root (margin N) (width s N) s.k
      (c/(64*P)*(root/(80^(s.k+1)*2^s.k)))*(N:ℝ)^(1+s.widthExponent s.k)/(log (N:ℝ))^(4*(s.k+1)) ≤
        ((passes H P*S/4:ℕ):ℝ) := by
  have hh : Tendsto (fun N : ℕ => c*(N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hc
  filter_upwards [leaves_eventually s hr,hh.eventually_ge_atTop (64*P),eventually_ge_atTop 2] with N hleaf hN hN'
  have hN₀ : (2:ℝ) ≤ N := by exact_mod_cast hN'
  have hp : 0 < (N:ℝ) := by linarith
  have hl : 0 < log (N:ℝ) := log_pos (by linarith)
  let H := c*N
  let S := count root (margin N) (width s N) s.k
  let J := passes H P
  have hJ : H/(8*P) ≤ J := passes_lower hP (by dsimp [H]; linarith)
  have hJ' : 8 ≤ J := by
    have hJ'' : (8:ℝ) ≤ J := ((le_div_iff₀ (by positivity : 0 < 8*P)).mpr (by dsimp [H]; linarith)).trans hJ
    exact_mod_cast hJ''
  have hA : 0 < root/(80^(s.k+1)*2^s.k) := by positivity
  have hS' : 0 < S := by
    have hS'' : (0:ℝ) < S := (div_pos (mul_pos hA (rpow_pos_of_pos hp _)) (pow_pos hl _)).trans_le hleaf
    exact_mod_cast hS''
  have hdim := dim_div (J:=J) (S:=S) (by nlinarith [Nat.mul_le_mul hJ' hS'])
  let C := root/(80^(s.k+1)*2^s.k)
  have hpos : 0 ≤ C*(N:ℝ)^(s.widthExponent s.k)/(log (N:ℝ))^(4*(s.k+1)) :=
    (div_pos (mul_pos hA (rpow_pos_of_pos hp _)) (pow_pos hl _)).le
  have hn := mul_le_mul hJ hleaf hpos (Nat.cast_nonneg J)
  change _ ≤ ((J*S/4:ℕ):ℝ)
  apply le_trans _ hdim
  push_cast
  rw [Real.rpow_add hp,Real.rpow_one]
  change H/(8*P)*(C*(N:ℝ)^(s.widthExponent s.k)/(log (N:ℝ))^(4*(s.k+1))) ≤ (J:ℝ)*S at hn
  calc
    _ = H/(8*P)*(C*(N:ℝ)^(s.widthExponent s.k)/(log (N:ℝ))^(4*(s.k+1)))/8 := by
      dsimp [H,C]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right hn (by norm_num)

end PredictiveMemory.CubicExperiment.Packing
