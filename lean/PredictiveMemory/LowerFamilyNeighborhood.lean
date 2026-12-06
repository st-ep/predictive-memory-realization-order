import PredictiveMemory.LowerFamilyScale
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform estimates for actual lifted Walsh observables near the common origin. -/
noncomputable section
open scoped BigOperators
open Finset Set Metric MvPolynomial
namespace PredictiveMemory.LowerFamily

private theorem poly_differentiable {n : ℕ} (p : Poly n) : Differentiable ℂ (fun w : Coord ℂ n => aeval w p) :=
  fun w => (hasFDeriv_poly p w).differentiableAt

private theorem field_differentiable {n : ℕ} (V : Field n) : Differentiable ℂ (evalField V : Coord ℂ n → Coord ℂ n) :=
  fun w => (hasFDeriv_field V w).differentiableAt

theorem read_bounds {n k : ℕ} (ξ : Units n k) (bs : List (Index n k)) {R : ℝ} (hR : 0<R)
    (h : ∀ b : Index n k, ∀ r : ℝ, 0<r → r≤R → ∀ w:Coord ℂ n, ‖w‖≤r → ‖evalField (selector ξ b) w‖ ≤ 2*r) :
    ∀ x : Coord ℂ n, x ∈ ball 0 (R/2^bs.length) → ‖aeval x (readProducts ξ bs)‖ ≤ 16^bs.length := by
  induction bs with
  | nil => intro x _; simp [readProducts]
  | cons b bs ih =>
    intro x hx; let r := R/2^bs.length
    have hr : 0<r := by dsimp [r]; positivity
    have hrR : r≤R := div_le_self hR.le (one_le_pow₀ (by norm_num))
    have hp := @LowerPulse.read_half (Coord ℂ n) _ _ _ (ContinuousLinearMap.proj 0) (Pi.single 0 1)
      ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin (n+1) => ℂ) 0).opNorm_le_bound zero_le_one
        (fun w => by simpa using norm_le_pi_norm w (0:Fin (n+1))))
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => by simp [Pi.single_apply]; split_ifs <;> simp))
      (evalField (selector ξ b)) (fun z : Coord ℂ n => aeval z (readProducts ξ bs)) r 2 (16^bs.length)
      hr (by norm_num) (by positivity) (field_differentiable _).differentiableOn (poly_differentiable _).differentiableOn
      (fun w hw => h b r hr hrR w (by simpa [mem_ball] using (le_of_lt (mem_ball.mp hw)))) ih x
      (by simpa [r,pow_succ,div_div] using hx)
    norm_num only [show (8:ℝ)*2=16 by norm_num] at hp
    simpa [readProducts,eval_readStep,pow_succ,mul_comm] using hp

theorem write_bounds {n k : ℕ} (hk : 0<k) (ξ : Units n k) (bs : List (Index n k)) {R : ℝ} (hR : 0<R) (hR1 : R≤1)
    (h : ∀ b : Index n k, ∀ r : ℝ, 0<r → r≤R → ∀ w:Coord ℂ n, ‖w‖≤r → ‖evalField (selector ξ b) w‖ ≤ 2*r) :
    ∀ x : Coord ℂ n, x ∈ ball 0 (R/2^bs.length) → ‖evalField (writeProducts ξ bs) x‖ ≤ 16^bs.length := by
  induction bs with
  | nil =>
    intro x hx; have hx' : ‖x‖ < R := by simpa [mem_ball] using hx
    exact (gain_radius hk ξ x (by linarith)).2.trans (by simp)
  | cons b bs ih =>
    intro x hx; let r := R/2^bs.length
    have hr : 0<r := by dsimp [r]; positivity
    have hrR : r≤R := div_le_self hR.le (one_le_pow₀ (by norm_num))
    have hp := LowerPulse.bracket_half (U:=evalField (selector ξ b)) (V:=evalField (writeProducts ξ bs))
      (C:=2) (B:=16^bs.length) hr (by norm_num) (by positivity) (field_differentiable _).differentiableOn (field_differentiable _).differentiableOn
      (fun w hw => h b r hr hrR w (by simpa [mem_ball] using (le_of_lt (mem_ball.mp hw)))) ih
      (x:=x) (by simpa [r,pow_succ,div_div] using hx)
    norm_num only [show (8:ℝ)*2=16 by norm_num] at hp
    simpa [writeProducts,eval_bracket,pow_succ,mul_comm] using hp

theorem norm_diff_origin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {f : E → V} {r M : ℝ} (hr : 0<r) (hf : Differentiable ℂ f)
    (h : ∀ x ∈ ball (0:E) r, ‖f x‖ ≤ M) {x : E} (hx : ‖x‖ < r/2) :
    ‖f x-f 0‖ ≤ (4*M/r)*‖x‖ := by
  have he := (convex_ball (0:E) (r/2)).norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℂ)
    (fun z _ => hf z) (fun z hz => LowerPulse.cauchy_half hr hf.differentiableOn h hz)
    (mem_ball_self (half_pos hr)) (by simpa [mem_ball] using hx : x ∈ ball 0 (r/2))
  simpa using he

/-- At all points in the smaller ball the deviation is controlled by a *single* Lipschitz
constant for all sign types and all chosen Walsh subsets. -/
theorem product_neighborhood (n : ℕ) : ∃ C : ℕ, 1≤C ∧ ∀ k : ℕ, 4≤k →
    let d := Fintype.card (Index n k)
    let r := ((k+1:ℝ)^C * 2^d)⁻¹
    ∀ (ξ : Units n k) (S : Finset (Index n k)) (x : Coord ℂ n), ‖x‖ < r/2 →
    ‖aeval x (readProducts ξ S.toList) - aeval (0 : Coord ℂ n) (readProducts ξ S.toList)‖ ≤ 4*16^d/r*‖x‖ ∧
    ‖evalField (writeProducts ξ S.toList) x-evalField (writeProducts ξ S.toList) (0 : Coord ℂ n)‖ ≤ 4*16^d/r*‖x‖ := by
  obtain ⟨C,hC,H⟩ := selector_near_origin n; refine ⟨C,hC,?_⟩; intro k hk
  let d := Fintype.card (Index n k); let R := ((k+1:ℝ)^C)⁻¹; let r := R/2^d
  have hR : 0<R := by dsimp [R]; positivity
  have hR1 : R≤1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by simp))
  have hr : 0<r := by dsimp [r]; positivity
  have he : ((k+1:ℝ)^C * 2^d)⁻¹ = r := by simp [r,R,div_eq_mul_inv,mul_comm]
  change ∀ _ _ _, _; intro ξ S x hx
  change ‖x‖ < ((k+1:ℝ)^C * 2^d)⁻¹/2 at hx; rw [he] at hx
  have hcard : S.toList.length ≤ d := by rw [Finset.length_toList]; exact Finset.card_le_univ _
  have hsub : ball (0 : Coord ℂ n) r ⊆ ball 0 (R/2^S.toList.length) :=
    ball_subset_ball (div_le_div_of_nonneg_left hR.le (by positivity) (pow_le_pow_right₀ (by norm_num) hcard))
  have ha := H k hk ξ
  have h1 := read_bounds ξ S.toList hR ha
  have h2 := write_bounds (by omega) ξ S.toList hR hR1 ha
  have hpow : (16:ℝ)^S.toList.length ≤ 16^d := pow_le_pow_right₀ (by norm_num) hcard
  rw [he]; exact ⟨norm_diff_origin hr (poly_differentiable _) (fun w hw => (h1 w (hsub hw)).trans hpow) hx,
    norm_diff_origin hr (field_differentiable _) (fun w hw => (h2 w (hsub hw)).trans hpow) hx⟩

end PredictiveMemory.LowerFamily
