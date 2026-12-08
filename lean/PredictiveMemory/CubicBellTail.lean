import PredictiveMemory.CubicSpatialBell

noncomputable section
open Set MeasureTheory Real Finset
namespace PredictiveMemory.CubicExperiment.SpatialBell

theorem density_le {c : ℝ} (hc : 0 < c) (β : ℝ) {m : ℕ} (hm : 0 < m) (x : ℝ) :
    value c β m x ≤ (1+c⁻¹^2)*(1+x^2)⁻¹ := by
  have dec : Antitone (fun n => value c β n x) := by
    apply antitone_nat_of_succ_le
    intro n
    change (∏ i ∈ range (n+1), _) ≤ value c β n x
    rw [prod_range_succ]
    exact mul_le_of_le_one_right (range_value c β n x).1 ((sq_le_one_iff_abs_le_one _).mpr (abs_sinc_le_one _))
  have first : value c β m x ≤ (sinc (c*x))^2 := by
    simpa [value,radius] using dec (show 1 ≤ m by omega)
  have key : (c*x)*sinc (c*x)=sin (c*x) := by
    by_cases h : c*x=0
    · simp [h]
    · rw [sinc_of_ne_zero h,mul_div_cancel₀ _ h]
  have bound := (sq_le_one_iff_abs_le_one _).mpr (abs_sin_le_one (c*x))
  rw [← key,mul_pow,mul_pow] at bound
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have p := mul_le_mul_of_nonneg_left first (sq_nonneg x)
  have upper : x^2*(sinc (c*x))^2 ≤ c⁻¹^2 := by
    rw [inv_pow,← one_div,le_div_iff₀ (sq_pos_of_pos hc)]; linarith only [bound]
  nlinarith only [p.trans upper,(range_value c β m x).2]

theorem integrable_value {c : ℝ} (hc : 0 < c) (β : ℝ) {m : ℕ} (hm : 0 < m) :
    Integrable (value c β m) :=
  (integrable_inv_one_add_sq.const_mul (1+c⁻¹^2)).mono' (continuous_value c β m).aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs,abs_of_nonneg (range_value c β m x).1] using density_le hc β hm x)

def area (c : ℝ) : ℝ := (1+c⁻¹^2)*(∫ x : ℝ, (1+x^2)⁻¹)

theorem integral_value {c : ℝ} (hc : 0 < c) (β : ℝ) {m : ℕ} (hm : 0 < m) :
    (∫ x, value c β m x) ≤ area c := by
  apply (integral_mono (integrable_value hc β hm) (integrable_inv_one_add_sq.const_mul _)
    (density_le hc β hm)).trans_eq
  exact integral_const_mul ..

theorem tail_of_scale {c β : ℝ} (hc : 0 < c) (hb : 0 < β) {m r : ℕ} (hr : r ≤ m)
    {x : ℝ} (hx : (r:ℝ) ≤ (c*|x|/2)^β) : value c β m x ≤ (1/4:ℝ)^r := by
  apply tail hc hr
  intro j hj
  have hj' : (j:ℝ)+1 ≤ (r:ℝ) := by exact_mod_cast (show j+1 ≤ r by omega)
  have base : 0 ≤ c*|x|/2 := by positivity
  have h := rpow_le_rpow (by positivity : 0 ≤ (j:ℝ)+1) (hj'.trans hx) (by positivity : 0 ≤ 1/β)
  rw [← rpow_mul base, mul_one_div_cancel hb.ne',rpow_one] at h
  unfold radius
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [h]

/-- Beyond the finite bandwidth-dependent threshold the same floor
continues to give a uniform bound on every larger real argument. -/
theorem tail_uniform {c β : ℝ} (hc : 0 < c) (hb : 0 < β) (m : ℕ) {x y : ℝ}
    (hy : 0 ≤ y) (hx : y ≤ |x|) :
    value c β m x ≤ exp (log 4 - log 4 * min (m:ℝ) ((c*y/2)^β)) := by
  let z := (c*y/2)^β
  let r := min m ⌊z⌋₊
  have h0 : 0 ≤ z := by unfold z; positivity
  have hz : z ≤ (c*|x|/2)^β := rpow_le_rpow (by positivity) (by gcongr) hb.le
  have rr : (r:ℝ) ≤ (c*|x|/2)^β := (Nat.cast_le.mpr (min_le_right m ⌊z⌋₊)).trans ((Nat.floor_le h0).trans hz)
  apply (tail_of_scale hc hb (min_le_left m ⌊z⌋₊) rr).trans
  have hr : min (m:ℝ) z ≤ (r:ℝ)+1 := by
    dsimp [r]
    by_cases hm : m ≤ ⌊z⌋₊
    · rw [min_eq_left hm]; linarith only [min_le_left (m:ℝ) z]
    · rw [min_eq_right (le_of_lt (lt_of_not_ge hm))]
      exact (min_le_right _ _).trans (Nat.lt_floor_add_one z).le
  have eqpow : (1/4:ℝ)^r=exp (-(r:ℝ)*log 4) := by
    rw [one_div,inv_pow,← Real.exp_log (by norm_num : 0 < (4:ℝ)),← exp_nat_mul,← exp_neg]; simp
  rw [eqpow, exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_left hr (log_nonneg (by norm_num : (1:ℝ) ≤ 4))]

end PredictiveMemory.CubicExperiment.SpatialBell
