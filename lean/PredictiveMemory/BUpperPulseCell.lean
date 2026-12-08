import PredictiveMemory.BUpperChordCell
import PredictiveMemory.BUpperCoarseFlow

/-! Regular dependence on a complex pulse duration multiplying a genuinely
measurable waveform on the unit time cell. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

theorem normalized_pulse_cell {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {n : ℕ} (U : NormalizedUnit n 1) (a : RawInput 1)
    {W : Set V} (hW : IsOpen W) (x : Control n)
    {r ℓ : ℝ} (hr : 0 < r) (hr' : r ≤ 1/16) (hℓ : 0 ≤ ℓ) (hsize : ℓ*120 ≤ r/2)
    (θ : V → ℂ) (hθ : DifferentiableOn ℂ θ W) (hlen : ∀ p ∈ W, ‖θ p‖ ≤ ℓ)
    (init : V → Upper.CState n) (hi : DifferentiableOn ℂ init W)
    (hic : ∀ p ∈ W, dist (init p) (Upper.complexify x.val) ≤ r/2) :
    ∃ Y : V → C(unitInterval,Upper.CState n), (∀ t, DifferentiableOn ℂ (fun p => Y p t) W) ∧
      (∀ p ∈ W, ∀ t : unitInterval, dist (Y p t) (Upper.complexify x.val) ≤ r ∧
        Y p t = init p + ∫ s in (0:ℝ)..t.val, θ p • chordDriver U a a 0 s (Y p (projIcc 0 1 zero_le_one s))) ∧
      ∀ p ∈ W, ∀ y : C(unitInterval,Upper.CState n), (∀ t, dist (y t) (Upper.complexify x.val) ≤ r ∧
        y t = init p + ∫ s in (0:ℝ)..t.val, θ p • chordDriver U a a 0 s (y (projIcc 0 1 zero_le_one s))) → Y p = y := by
  let c := Upper.complexify x.val
  let F (p : V) (s : ℝ) (z : Upper.CState n) := θ p • chordDriver U a a 0 s z
  have hbt : closedBall c r ⊆ tube n := fun _ hz => Upper.ball_subset_tube x.2
    ((mem_closedBall.mp hz).trans_lt (by linarith : r < 1/4))
  apply measurable_picard_cell_unique hW c (M:=ℓ*120) (d:=r/2) (K:=1/2) (by positivity) (by positivity)
    (by linarith) (by norm_num) init hi hic F
  · intro p _ y hy hyB
    have hc (j : Fin 2) : Continuous (fun s => chordRow U j (y s)) :=
      (chordRow_holo U j).continuousOn.comp_continuous hy (fun s => hbt (hyB s))
    exact (measurable_const.smul ((hc 0).measurable.add ((chordSignal_measurable a a 0).smul (hc 1).measurable))).aestronglyMeasurable
  · intro s
    let D := W ×ˢ closedBall c r
    have hrow (j : Fin 2) : DifferentiableOn ℂ (fun v : V × Upper.CState n => chordRow U j v.2) D :=
      (chordRow_holo U j).comp differentiableOn_snd fun _ h => hbt h.2
    have hs : DifferentiableOn ℂ (fun v : V × Upper.CState n => chordSignal a a 0 s) D :=
      differentiableOn_const _
    exact (hθ.comp differentiableOn_fst (fun _ h => h.1)).smul ((hrow 0).add (hs.smul (hrow 1)))
  · intro p hp s z hz
    rw [show F p s z = θ p • chordDriver U a a 0 s z from rfl,norm_smul]
    exact mul_le_mul (hlen p hp) (chordDriver_bound U a a (by simp : ‖(0:ℂ)‖ ≤ 2) s (hbt hz)) (norm_nonneg _) hℓ
  · intro p hp s
    let G := chordDriver U a a 0 s
    have hG : DifferentiableOn ℂ G (tube n) := (chordRow_holo U 0).add
      ((differentiableOn_const (chordSignal a a 0 s)).smul (chordRow_holo U 1))
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    have hin : ball z (3/16:ℝ) ⊆ tube n := by
      intro w h
      apply Upper.ball_subset_tube x.2
      change dist w c < _
      linarith only [dist_triangle w z c,mem_ball.mp h,mem_closedBall.mp hz,hr']
    have hmap : MapsTo G (ball z (3/16:ℝ)) (closedBall (G z) 240) := by
      intro w h
      change dist (G w) (G z) ≤ 240
      rw [dist_eq_norm]
      have b₁ : ‖G w‖ ≤ 120 := chordDriver_bound U a a (by simp : ‖(0:ℂ)‖ ≤ 2) s (hin h)
      have b₂ : ‖G z‖ ≤ 120 := chordDriver_bound U a a (by simp : ‖(0:ℂ)‖ ≤ 2) s (hbt hz)
      exact (norm_sub_le _ _).trans (by linarith)
    have hyball : y ∈ ball z (3/16:ℝ) := by
      rw [mem_ball]
      linarith only [dist_triangle_right y z c,mem_closedBall.mp hy,mem_closedBall.mp hz,hr']
    have hdist := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hG.mono hin) hmap hyball
    change dist (θ p • G y) (θ p • G z) ≤ _
    rw [dist_eq_norm,← smul_sub,norm_smul,← dist_eq_norm]
    calc _ ≤ ℓ*(240 / (3/16) * dist y z) := mul_le_mul (hlen p hp) hdist dist_nonneg hℓ
         _ ≤ (1/2:ℝ) * dist y z := by rw [← mul_assoc]; gcongr; linarith
         _ = _ := by norm_num

end PredictiveMemory.Cubic
