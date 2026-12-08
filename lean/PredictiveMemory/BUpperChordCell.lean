import PredictiveMemory.BUpperMeasurablePicard
import PredictiveMemory.BUpperPerturbation

/-! A short cell of the complex extension of an actual scalar affine input chord. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

def chordSignal (a b : RawInput 1) (p : ℂ) (t : ℝ) : ℂ :=
  ((a.val t).val 0 : ℂ) + p * (((b.val t).val 0 : ℂ) - ((a.val t).val 0 : ℂ))

theorem chordSignal_measurable (a b : RawInput 1) (p : ℂ) : Measurable (chordSignal a b p) := by
  have h (u : RawInput 1) : Measurable (fun t => ((u.val t).val 0 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply 0).comp (measurable_subtype_coe.comp u.property))
  exact (h a).add (measurable_const.mul ((h b).sub (h a)))

theorem chordSignal_bound (a b : RawInput 1) {p : ℂ} (hp : ‖p‖ ≤ 2) (s : ℝ) :
    ‖chordSignal a b p s‖ ≤ 5 := by
  have hn (u : RawInput 1) : ‖((u.val s).val 0 : ℂ)‖ ≤ 1 := by simpa using (u.val s).property 0
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have hsub := (norm_sub_le ((b.val s).val 0 : ℂ) ((a.val s).val 0 : ℂ)).trans (add_le_add (hn b) (hn a))
  linarith only [hn a,mul_le_mul hp hsub (norm_nonneg _) (by norm_num : (0:ℝ)≤2)]

def chordRow {n : ℕ} (U : NormalizedUnit n 1) (j : Fin 2) (z : Upper.CState n) : Upper.CState n :=
  fun i => Upper.complexComponent U j i z

theorem chordRow_holo {n : ℕ} (U : NormalizedUnit n 1) (j : Fin 2) :
    DifferentiableOn ℂ (chordRow U j) (tube n) := fun z hz => differentiableWithinAt_pi.mpr
      fun i => (Upper.complexComponent_spec U j i).1 z hz

theorem chordRow_bound {n : ℕ} (U : NormalizedUnit n 1) (j : Fin 2) {z : Upper.CState n} (hz : z ∈ tube n) :
    ‖chordRow U j z‖ ≤ 20 := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤20)).mpr
      fun i => (Upper.complexComponent_spec U j i).2.1 z hz

def chordDriver {n : ℕ} (U : NormalizedUnit n 1) (a b : RawInput 1) (p : ℂ) (s : ℝ)
    (z : Upper.CState n) : Upper.CState n := chordRow U 0 z + chordSignal a b p s • chordRow U 1 z

theorem chordDriver_bound {n : ℕ} (U : NormalizedUnit n 1) (a b : RawInput 1) {p : ℂ}
    (hp : ‖p‖ ≤ 2) (s : ℝ) {z : Upper.CState n} (hz : z ∈ tube n) : ‖chordDriver U a b p s z‖ ≤ 120 := by
  apply (norm_add_le _ _).trans
  rw [norm_smul]
  linarith only [chordRow_bound U 0 hz,mul_le_mul (chordSignal_bound a b hp s) (chordRow_bound U 1 hz)
    (norm_nonneg _) (by norm_num : (0:ℝ)≤5)]

/-- Complex parameter dependence of a normalized plant throughout a complete short time cell.
The threshold for the cell length and the size of the parameter domain are uniform over
all normalized units and measurable waveforms. The waveforms are expressed in rescaled
time, and `ℓ` is the physical duration. -/
theorem normalized_chord_cell {n : ℕ} (U : NormalizedUnit n 1) (a b : RawInput 1)
    {W : Set ℂ} (hW : IsOpen W) (hw : ∀ p ∈ W, ‖p‖ ≤ 2) (x : Control n)
    {r ℓ : ℝ} (hr : 0 < r) (hr' : r ≤ 1/16) (hℓ : 0 ≤ ℓ) (hsize : ℓ*120 ≤ r/2)
    (init : ℂ → Upper.CState n) (hi : DifferentiableOn ℂ init W)
    (hic : ∀ p ∈ W, dist (init p) (Upper.complexify x.val) ≤ r/2) :
    ∃ Y : ℂ → C(unitInterval,Upper.CState n), (∀ t, DifferentiableOn ℂ (fun p => Y p t) W) ∧
      ∀ p ∈ W, ∀ t : unitInterval, dist (Y p t) (Upper.complexify x.val) ≤ r ∧
        Y p t = init p + ∫ s in (0:ℝ)..t.val, (ℓ:ℂ) • chordDriver U a b p s (Y p (projIcc 0 1 zero_le_one s)) := by
  let c := Upper.complexify x.val
  let F (p : ℂ) (s : ℝ) (z : Upper.CState n) := (ℓ:ℂ) • chordDriver U a b p s z
  have hbt : closedBall c r ⊆ tube n := fun _ hz => Upper.ball_subset_tube x.2
    ((mem_closedBall.mp hz).trans_lt (by linarith : r < 1/4))
  have hnorm : ‖(ℓ:ℂ)‖ = ℓ := Complex.norm_of_nonneg hℓ
  apply measurable_picard_cell hW c (M:=ℓ*120) (d:=r/2) (K:=1/2) (by positivity) (by positivity)
    (by linarith) (by norm_num) init hi hic F
  · intro p _ y hy hyB
    have hc (j : Fin 2) : Continuous (fun s => chordRow U j (y s)) :=
      (chordRow_holo U j).continuousOn.comp_continuous hy (fun s => hbt (hyB s))
    exact (measurable_const.smul ((hc 0).measurable.add ((chordSignal_measurable a b p).smul (hc 1).measurable))).aestronglyMeasurable
  · intro s
    let D := W ×ˢ closedBall c r
    have hrow (j : Fin 2) : DifferentiableOn ℂ (fun v : ℂ × Upper.CState n => chordRow U j v.2) D :=
      (chordRow_holo U j).comp differentiableOn_snd fun _ h => hbt h.2
    have hs : DifferentiableOn ℂ (fun v : ℂ × Upper.CState n => chordSignal a b v.1 s) D :=
      (differentiableOn_const _).add (differentiableOn_fst.mul (differentiableOn_const _))
    exact (differentiableOn_const (s:=D) (ℓ:ℂ)).smul ((hrow 0).add (hs.smul (hrow 1)))
  · intro p hp s z hz
    rw [show F p s z = (ℓ:ℂ) • chordDriver U a b p s z from rfl,norm_smul,hnorm]
    gcongr
    exact chordDriver_bound U a b (hw p hp) s (hbt hz)
  · intro p hp s
    let G := chordDriver U a b p s
    have hG : DifferentiableOn ℂ G (tube n) := (chordRow_holo U 0).add
      ((differentiableOn_const (chordSignal a b p s)).smul (chordRow_holo U 1))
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
      have b₁ : ‖G w‖ ≤ 120 := chordDriver_bound U a b (hw p hp) s (hin h)
      have b₂ : ‖G z‖ ≤ 120 := chordDriver_bound U a b (hw p hp) s (hbt hz)
      exact (norm_sub_le _ _).trans (by linarith)
    have hyball : y ∈ ball z (3/16:ℝ) := by
      rw [mem_ball]
      linarith only [dist_triangle_right y z c,mem_closedBall.mp hy,mem_closedBall.mp hz,hr']
    have hdist := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hG.mono hin) hmap hyball
    change dist ((ℓ:ℂ) • G y) ((ℓ:ℂ) • G z) ≤ _
    rw [dist_eq_norm,← smul_sub,norm_smul,hnorm,← dist_eq_norm]
    calc _ ≤ ℓ*(240 / (3/16) * dist y z) := mul_le_mul_of_nonneg_left hdist hℓ
         _ ≤ (1/2:ℝ) * dist y z := by rw [← mul_assoc]; gcongr; linarith
         _ = _ := by norm_num

end PredictiveMemory.Cubic
