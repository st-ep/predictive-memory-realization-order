import PredictiveMemory.LowerFamilyCalculus
import PredictiveMemory.LowerPulseRadius

/-! Complex analytic size of the actual common Lie expressions. -/
noncomputable section
open scoped BigOperators
open Finset Set Metric MvPolynomial
namespace PredictiveMemory.LowerFamily

theorem add_eval {n : ℕ} (V W : Field n) (z : Coord ℂ n) : evalField (V+W) z = evalField V z + evalField W z := by
  ext1 i; simp [evalField]

theorem smul_eval {n : ℕ} (c : ℝ) (V : Field n) (z : Coord ℂ n) : evalField (c • V) z = (c:ℂ) • evalField V z := by
  ext1 i; simp [evalField,← C_mul']

theorem gain_radius {n k : ℕ} (hk : 0 < k) (ξ : Units n k) (z : Coord ℂ n) (hz : ‖z‖ ≤ 2) :
    ‖evalField (A n) z‖ ≤ 4 ∧ ‖evalField (B ξ) z‖ ≤ 1 := by
  have hzi : ∀ i, ‖z i‖ ≤ 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).mp hz
  constructor <;> apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr <;> intro i
  · rw [evalA_complex,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [(rate_bounds i).1])]
    exact (mul_le_mul (rate_bounds i).2 (hzi i) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  · rw [evalB_complex]; apply (norm_add_le _ _).trans; split_ifs
    · norm_num; linarith [polynomial_norm_le hk ξ z hzi]
    · norm_num

theorem cauchy_field {n : ℕ} (V : Field n) {r δ M : ℝ} (hδ : 0<δ) (z : Coord ℂ n) (hz : ‖z‖ ≤ r)
    (hb : ∀ w : Coord ℂ n, ‖w‖ ≤ r+δ → ‖evalField V w‖ ≤ M) : ‖fderiv ℂ (evalField V) z‖ ≤ 2*M/δ := by
  have hc (w : Coord ℂ n) (hw : w ∈ ball z δ) : ‖w‖ ≤ r+δ := by
    rw [mem_ball,dist_eq_norm] at hw; have := norm_add_le (w-z) z; rw [sub_add_cancel] at this; linarith
  have hmap : MapsTo (evalField V) (ball z δ) (closedBall (evalField V z) (2*M)) := by
    intro w hw; rw [mem_closedBall,dist_eq_norm]; exact (norm_sub_le _ _).trans (by linarith [hb w (hc w hw),hb z (by linarith)])
  exact Complex.norm_fderiv_le_div_of_mapsTo_ball (fun w _ => (hasFDeriv_field V w).differentiableAt.differentiableWithinAt) hmap hδ

namespace LieExpr

theorem length_pos (a : LieExpr) : 0<a.length := by induction a <;> simp only [length] <;> omega

/-- Each bracket consumes one radial loss. The exponent `2ℓ−1` also bounds unbalanced trees. -/
theorem field_bound {n k : ℕ} (hk : 0<k) (ξ : Units n k) (a : LieExpr) {δ K : ℝ}
    (hδ : 0<δ) (hK : 4 ≤ K) (hD : 2/δ ≤ K) (r : ℝ)
    (hR : r+a.length*δ ≤ 2) (z : Coord ℂ n) (hz : ‖z‖ ≤ r) :
    ‖evalField (a.field ξ) z‖ ≤ a.cost * K^(2*a.length-1) := by
  have hK1 : (1:ℝ) ≤ K := by linarith
  have hK0 : 0 ≤ K := by linarith
  induction a generalizing r z with
  | drift =>
    simp only [field,cost,length] at *; norm_num at hR ⊢
    exact ((gain_radius hk ξ z (by linarith)).1).trans hK
  | input =>
    simp only [field,cost,length] at *; norm_num at hR ⊢
    exact ((gain_radius hk ξ z (by linarith)).2).trans (by linarith)
  | scale c a ih =>
    simp only [field,cost,length,smul_eval,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih r hR z hz) (abs_nonneg _)
  | add a b ia ib =>
    have ha := le_max_left a.length b.length; have hb := le_max_right a.length b.length
    change r + (max a.length b.length : ℕ)*δ ≤ 2 at hR
    have hpa : 2*a.length-1 ≤ 2*max a.length b.length-1 := by omega
    have hpb : 2*b.length-1 ≤ 2*max a.length b.length-1 := by omega
    rw [field,add_eval]; apply (norm_add_le _ _).trans; rw [cost,length,add_mul]
    apply add_le_add
    · apply (ia r (by exact (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hδ.le) _).trans hR) z hz).trans
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK1 hpa) (cost_nonneg _)
    · apply (ib r (by exact (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hδ.le) _).trans hR) z hz).trans
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK1 hpb) (cost_nonneg _)
  | comm a b ia ib =>
    let Ma := a.cost*K^(2*a.length-1)
    let Mb := b.cost*K^(2*b.length-1)
    have ha := a.length_pos; have hb := b.length_pos
    have hab : r+(a.length+b.length : ℕ)*δ ≤ 2 := hR
    push_cast at hab; rw [add_mul] at hab
    have hp {p : ℕ} (h : 0<p) : δ ≤ p*δ := by
      simpa using mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ p by exact_mod_cast h) hδ.le
    have hMa : ∀ w : Coord ℂ n, ‖w‖ ≤ r+δ → ‖evalField (a.field ξ) w‖ ≤ Ma := ia (r+δ) (by linarith [hp hb])
    have hMb : ∀ w : Coord ℂ n, ‖w‖ ≤ r+δ → ‖evalField (b.field ξ) w‖ ≤ Mb := ib (r+δ) (by linarith [hp ha])
    have ha0 : 0≤Ma := mul_nonneg (cost_nonneg _) (pow_nonneg hK0 _)
    have hb0 : 0≤Mb := mul_nonneg (cost_nonneg _) (pow_nonneg hK0 _)
    have hdA := (cauchy_field _ hδ z hz hMa).trans (show 2*Ma/δ ≤ K*Ma by linarith [mul_le_mul_of_nonneg_right hD ha0,show 2*Ma/δ=(2/δ)*Ma by ring])
    have hdB := (cauchy_field _ hδ z hz hMb).trans (show 2*Mb/δ ≤ K*Mb by linarith [mul_le_mul_of_nonneg_right hD hb0,show 2*Mb/δ=(2/δ)*Mb by ring])
    rw [field,eval_bracket]; apply (norm_sub_le _ _).trans
    apply (add_le_add (((fderiv ℂ _ z).le_opNorm _).trans (mul_le_mul hdB (hMa z (by linarith)) (norm_nonneg _) (mul_nonneg hK0 hb0)))
      (((fderiv ℂ _ z).le_opNorm _).trans (mul_le_mul hdA (hMb z (by linarith)) (norm_nonneg _) (mul_nonneg hK0 ha0)))).trans_eq
    have hN : 2*(a.length+b.length)-1 = ((2*a.length-1)+(2*b.length-1))+1 := by omega
    simp only [cost,length,hN,pow_succ,pow_add,Ma,Mb]; ring

theorem field_bound_unit {n k : ℕ} (hk : 0<k) (ξ : Units n k) (a : LieExpr) (z : Coord ℂ n) (hz : ‖z‖≤1) :
    ‖evalField (a.field ξ) z‖ ≤ a.cost * (4*a.length : ℝ)^(2*a.length-1) := by
  have h : (1:ℝ) ≤ a.length := by exact_mod_cast a.length_pos
  apply field_bound hk ξ a (δ := (a.length : ℝ)⁻¹) (by positivity) (by linarith) (by rw [div_inv_eq_mul]; linarith) 1 _ z hz
  norm_num [ne_of_gt (by linarith : 0<(a.length:ℝ))]

end LieExpr
end PredictiveMemory.LowerFamily
