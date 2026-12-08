import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic

/-! At any one integer scale only finitely many sinc factors are needed.
The support size and the constants in the spatial integral and Lipschitz
bounds are independent of the truncation. -/
noncomputable section
open Set MeasureTheory Real Finset
namespace PredictiveMemory.CubicExperiment.SpatialBell

def radius (c β : ℝ) (j : ℕ) : ℝ := c/((j:ℝ)+1)^(1/β)
def value (c β : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ∏ j ∈ range m, (sinc (radius c β j*x))^2

theorem radius_pos {c : ℝ} (hc : 0 < c) (β : ℝ) (j : ℕ) : 0 < radius c β j := by
  unfold radius; positivity

theorem exists_small_radius {β : ℝ} (hb : 0 < β) (hb' : β < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ m, ∑ j ∈ range m, radius c β j ≤ 1/4 := by
  let h := fun j : ℕ => 1/((j:ℝ)+1)^(1/β)
  have sm : Summable h := by
    have p : 1 < 1/β := (lt_div_iff₀ hb).mpr (by linarith)
    have sm₀ := Real.summable_one_div_nat_rpow.mpr p
    have sm₁ := (summable_nat_add_iff (f := fun n : ℕ => 1/(n:ℝ)^(1/β)) 1).mpr sm₀
    simpa only [h,Nat.cast_add,Nat.cast_one] using sm₁
  have pos (j) : 0 ≤ h j := by dsimp [h]; positivity
  let M := ∑' j, h j
  have hm : 0 ≤ M := tsum_nonneg pos
  let c := 1/(4*(1+M))
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,fun m => ?_⟩
  calc _ = c * ∑ i ∈ range m, h i := by simp [radius,h,mul_sum,div_eq_mul_inv]
       _ ≤ c*M := mul_le_mul_of_nonneg_left (sm.sum_le_tsum _ (fun j _ => pos j)) hc.le
       _ ≤ 1/4 := by dsimp [c]; rw [one_div_mul_eq_div]; apply (div_le_iff₀ (by positivity)).mpr; linarith

theorem range_value (c β : ℝ) (m : ℕ) (x : ℝ) : value c β m x ∈ Icc (0:ℝ) 1 := by
  exact ⟨prod_nonneg (fun _ _ => sq_nonneg _),prod_le_one (fun _ _ => sq_nonneg _)
    (fun i _ => by have h := Real.abs_sinc_le_one (radius c β i*x); rw [sq_le_one_iff_abs_le_one]; exact h)⟩

theorem continuous_value (c β : ℝ) (m : ℕ) : Continuous (value c β m) := by
  unfold value
  apply continuous_finset_prod
  intro i _
  exact (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2

theorem sinc_mean (x : ℝ) : sinc x = ∫ t in (0:ℝ)..1, cos (x*t) := by
  by_cases hx : x=0
  · simp [hx]
  · rw [intervalIntegral.integral_comp_mul_left cos hx]
    simp [Real.sinc_of_ne_zero hx,integral_cos,div_eq_inv_mul]

theorem sinc_lip (x y : ℝ) : |sinc x-sinc y| ≤ |x-y| := by
  rw [sinc_mean x,sinc_mean y,← intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
  apply (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
  calc _ ≤ ∫ _t in (0:ℝ)..1, |x-y| := by
          apply intervalIntegral.integral_mono_on zero_le_one (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const
          intro t ht
          apply (abs_cos_sub_cos_le ..).trans
          rw [← sub_mul,abs_mul,abs_of_nonneg ht.1]
          exact mul_le_of_le_one_right (abs_nonneg _) ht.2
       _ = _ := by simp

theorem value_lip {c : ℝ} (hc : 0 < c) (β : ℝ) (m : ℕ) (x y : ℝ) :
    |value c β m x-value c β m y| ≤ 2*(∑ j ∈ range m, radius c β j)*|x-y| := by
  induction m with
  | zero => simp [value]
  | succ m ih =>
    let a := sinc (radius c β m*x)
    let b := sinc (radius c β m*y)
    have ha : |a| ≤ 1 := abs_sinc_le_one _
    have hb : |b| ≤ 1 := abs_sinc_le_one _
    have hs : |a+b| ≤ 2 := (abs_add_le ..).trans (by linarith)
    have hd : |a-b| ≤ radius c β m*|x-y| := by
      apply (sinc_lip ..).trans_eq
      rw [← mul_sub,abs_mul,abs_of_pos (radius_pos hc ..)]
    have hs' : |a^2-b^2| ≤ 2*(radius c β m*|x-y|) := by
      rw [show a^2-b^2=(a+b)*(a-b) by ring,abs_mul]
      exact mul_le_mul hs hd (abs_nonneg _) (by norm_num)
    have eqv (z) : value c β (m+1) z = value c β m z*(sinc (radius c β m*z))^2 := prod_range_succ ..
    rw [eqv,eqv,sum_range_succ]
    change |value c β m x*a^2-value c β m y*b^2| ≤ _
    rw [show value c β m x*a^2-value c β m y*b^2=
      (value c β m x-value c β m y)*a^2+value c β m y*(a^2-b^2) by ring]
    apply (abs_add_le ..).trans
    simp only [abs_mul,abs_of_nonneg (sq_nonneg a),abs_of_nonneg (range_value c β m y).1]
    have a2 : a^2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr ha
    apply (add_le_add (mul_le_of_le_one_right (abs_nonneg _) a2)
      (mul_le_of_le_one_left (abs_nonneg _) (range_value c β m y).2)).trans
    linarith only [ih,hs']

theorem near_zero {c β : ℝ} (hc : 0 < c) (m : ℕ) (hr : ∑ j ∈ range m, radius c β j ≤ 1/4)
    {x : ℝ} (hx : |x| ≤ 1) : 1/2 ≤ value c β m x := by
  have h := value_lip hc β m x 0
  have h' := mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num : 0 ≤ (2:ℝ))) hx (abs_nonneg _) (by norm_num)
  simp only [value,mul_zero,sinc_zero,one_pow,prod_const_one,sub_zero] at h
  unfold value
  linarith only [(abs_le.mp (h.trans h')).1]

/-- Each of the first r factors is at most 1/4 past its first large argument. -/
theorem tail {c β : ℝ} (hc : 0 < c) {m r : ℕ} (hr : r ≤ m) {x : ℝ}
    (hx : ∀ i < r, 2 ≤ radius c β i*|x|) : value c β m x ≤ (1/4 : ℝ)^r := by
  have small (i) (hi : i < r) : (sinc (radius c β i*x))^2 ≤ 1/4 := by
    have amp := hx i hi
    rw [← abs_of_pos (radius_pos hc β i),← abs_mul] at amp
    have nz := abs_pos.mp (show 0 < |radius c β i*x| by linarith)
    rw [Real.sinc_of_ne_zero nz,div_pow]
    apply (div_le_iff₀ (sq_pos_of_ne_zero nz)).mpr
    have h1 := (sq_le_one_iff_abs_le_one _).mpr (abs_sin_le_one (radius c β i*x))
    nlinarith [sq_abs (radius c β i*x),sq_nonneg (|radius c β i*x|-2)]
  have dec : Antitone (fun n => value c β n x) := by
    apply antitone_nat_of_succ_le
    intro n
    change (∏ i ∈ range (n+1), _) ≤ value c β n x
    rw [prod_range_succ]
    exact mul_le_of_le_one_right (range_value c β n x).1 ((sq_le_one_iff_abs_le_one _).mpr (abs_sinc_le_one _))
  apply (dec hr).trans
  simpa only [prod_const,card_range] using
    prod_le_prod (s:=range r) (fun i _ => sq_nonneg (sinc (radius c β i*x)))
      (fun i hi => small i (mem_range.mp hi))

end PredictiveMemory.CubicExperiment.SpatialBell
