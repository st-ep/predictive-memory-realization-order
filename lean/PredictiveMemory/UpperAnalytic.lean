import PredictiveMemory.Model
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic

/-! Uniform analytic estimates in the sup norm on the real cube. -/

noncomputable section
open Set Metric Real
open scoped NNReal

namespace PredictiveMemory.Upper

def complexify {n : ℕ} (x : State n) : Fin n → ℂ := fun b => x b

private theorem dist_complex_real (x y : ℝ) : dist (x:ℂ) y = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]

theorem complexify_dist {n : ℕ} (x y : State n) : dist (complexify x) (complexify y) = dist x y := by
  apply le_antisymm
  · apply (dist_pi_le_iff dist_nonneg).mpr
    intro b
    exact (dist_complex_real _ _).trans_le (dist_le_pi_dist x y b)
  · apply (dist_pi_le_iff dist_nonneg).mpr
    intro b
    exact (dist_complex_real _ _).symm.trans_le (dist_le_pi_dist (complexify x) (complexify y) b)

theorem ball_subset_tube {n : ℕ} {x : State n} (hx : x ∈ cube n) :
    ball (complexify x) (1/4 : ℝ) ⊆ tube n := by
  intro z hz
  refine ⟨x, hx, fun b => ?_⟩
  change ‖z b - (complexify x) b‖ < _
  rw [← dist_eq_norm]
  exact (dist_le_pi_dist z (complexify x) b).trans_lt hz

/-- Every normalized field component and readout has the same Lipschitz
constant on its cube. Schwarz on the complex ball at x controls nearby y.
For farther points, the normalized sup bound suffices. -/
theorem normalized_lipschitz {n : ℕ} {f : State n → ℝ} (h : HasNormalizedExtension f) :
    LipschitzOnWith 160 f (cube n) := by
  obtain ⟨F, hd, hb, hr⟩ := h
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have cx : complexify x ∈ tube n := ball_subset_tube hx (mem_ball_self (by norm_num))
  have cy : complexify y ∈ tube n := ball_subset_tube hy (mem_ball_self (by norm_num))
  have bound {u v : Fin n → ℂ} (hu : u ∈ tube n) (hv : v ∈ tube n) :
      dist (F u) (F v) ≤ 40 := by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hb u hu, hb v hv])
  have hreal : dist (f x) (f y) = dist (F (complexify x)) (F (complexify y)) := by
    rw [show F (complexify x) = (f x : ℂ) from hr x hx, show F (complexify y) = (f y : ℂ) from hr y hy,
      dist_complex_real]
  rw [hreal, ← complexify_dist]
  change _ ≤ (160:ℝ) * _
  by_cases hclose : dist (complexify x) (complexify y) < (1/4:ℝ)
  · have hm : MapsTo F (ball (complexify y) (1/4:ℝ)) (closedBall (F (complexify y)) 40) :=
      fun _ hz => bound (ball_subset_tube hy hz) cy
    convert Complex.dist_le_div_mul_dist_of_mapsTo_ball
      (hd.mono (ball_subset_tube hy)) hm hclose using 1
    norm_num
  · linarith [bound cx cy]

theorem normalized_bound {n : ℕ} {f : State n → ℝ} (h : HasNormalizedExtension f)
    {x : State n} (hx : x ∈ cube n) : |f x| ≤ 20 := by
  obtain ⟨F, _, hb, hr⟩ := h
  have hc : complexify x ∈ tube n := ball_subset_tube hx (mem_ball_self (by norm_num))
  simpa only [show F (complexify x) = (f x : ℂ) from hr x hx, Complex.norm_real, Real.norm_eq_abs]
    using hb (complexify x) hc

end PredictiveMemory.Upper
