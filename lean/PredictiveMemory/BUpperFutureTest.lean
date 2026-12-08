import PredictiveMemory.BUpperPulseObservation

/-! Uniform joint-state holomorphy of the future output test at each physical
cell entry; every pulse and cell trajectory in a sufficiently small ball may
use the same chart. -/
noncomputable section
open Set Metric
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

theorem local_future_test {n : ℕ} (U : NormalizedUnit n 1) (x : Control n) (v : Input 1) (t : ℝ≥0) :
    ∃ g : Upper.CState n → ℂ, DifferentiableOn ℂ g (ball (Upper.complexify x.val) (pulseRange n)) ∧
      (∀ z ∈ ball (Upper.complexify x.val) (pulseRange n), ‖g z‖ ≤ 20) ∧
      ∀ y : Control n, dist y.val x.val < pulseRange n → g (Upper.complexify y.val) =
        (U.readout (U.trajectory y.val y.2 v t):ℂ) := by
  let W := ball (Upper.complexify x.val) (pulseRange n)
  obtain ⟨Y,hY,hmem,hreal⟩ := future_unit_chart U (inputRep v) x (W:=W) isOpen_ball id differentiableOn_id
    (fun z hz => pulse_range_energy (by simpa only [id,←dist_eq_norm] using (mem_ball.mp hz).le)) t.2
  obtain ⟨D,hD,hB,htrace⟩ := U.readout_holo
  refine ⟨D ∘ Y,hD.comp hY hmem,fun z hz => hB _ (hmem z hz),fun y hy => ?_⟩
  have hyW : Upper.complexify y.val ∈ W := by simpa only [W,mem_ball,Upper.complexify_dist] using hy
  have h := hreal _ hyW y rfl
  have hv : inputOf (inputRep v) = v := Quotient.out_eq v
  change D (Y (Upper.complexify y.val)) = _
  rw [h,hv]
  exact htrace _ (U.invariant _ _ t (by rw [U.initial]; exact y.2) (U.solves _ _ _ _))

/-- A bounded future chart admits all chronological derivatives at physical
points with a fixed radius loss per letter. -/
theorem word_ball_bound {n : ℕ} (U : NormalizedUnit n 1) (x : Control n) (w : List (Fin 2))
    {g : Upper.CState n → ℂ} {r δ B : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hsize : r+w.length*δ ≤ 1/4)
    (hg : DifferentiableOn ℂ g (ball (Upper.complexify x.val) (r+w.length*δ)))
    (hb : ∀ z ∈ ball (Upper.complexify x.val) (r+w.length*δ), ‖g z‖ ≤ B) :
    DifferentiableOn ℂ (Upper.wordOp U w g) (ball (Upper.complexify x.val) r) ∧
      ∀ z ∈ ball (Upper.complexify x.val) r, ‖Upper.wordOp U w g z‖ ≤ (40*(n:ℝ)/δ)^w.length*B := by
  let c := Upper.complexify x.val
  induction w generalizing r with
  | nil => simpa [Upper.wordOp] using And.intro hg hb
  | cons j w ih =>
    have he : r+((j::w).length:ℝ)*δ = (r+δ)+(w.length:ℝ)*δ := by simp; ring
    rw [he] at hg hb hsize
    obtain ⟨H,K⟩ := ih (r:=r+δ) (add_pos hr hδ) hsize hg hb
    let G := Upper.wordOp U w g
    let A := (40*(n:ℝ)/δ)^w.length*B
    have h₀ : r ≤ 1/4 := by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) w.length) hδ.le]
    have hs : ball c r ⊆ ball c (r+δ) := ball_subset_ball (le_add_of_nonneg_right hδ.le)
    have hT : ball c r ⊆ tube n := fun _ hz => Upper.ball_subset_tube x.2 ((mem_ball.mp hz).trans_le h₀)
    constructor
    · change DifferentiableOn ℂ (Upper.derivAlong U j (Upper.wordOp U w g)) (ball c r)
      unfold Upper.derivAlong
      exact DifferentiableOn.fun_sum fun i _ => ((Upper.complexComponent_spec U j i).1.mono hT).mul
        ((Upper.holo_direction isOpen_ball H K _ (Upper.norm_basis i)).mono hs)
    · intro z hz
      have hz' : z ∈ ball c r := hz
      have hsub : ball z δ ⊆ ball c (r+δ) := fun y hy =>
        (dist_triangle y z c).trans_lt (by linarith only [mem_ball.mp hz',mem_ball.mp hy])
      have hm : MapsTo G (ball z δ) (closedBall (G z) (2*A)) := by
        intro y hy
        change dist (G y) (G z) ≤ 2*A
        rw [dist_eq_norm]
        exact (norm_sub_le ..).trans (by dsimp only [G,A]; linarith only [K y (hsub hy),K z (hs hz)])
      have hd := Complex.norm_fderiv_le_div_of_mapsTo_ball (H.mono hsub) hm hδ
      calc
        _ ≤ ∑ i, ‖Upper.complexComponent U j i z * fderiv ℂ G z (Upper.basis i)‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, 20*(2*A/δ) := by
              apply Finset.sum_le_sum
              intro i _
              rw [norm_mul]
              exact mul_le_mul ((Upper.complexComponent_spec U j i).2.1 z (hT hz))
                (((fderiv ℂ G z).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) (Upper.norm_basis i)).trans hd))
                (norm_nonneg _) (by norm_num)
        _ = _ := by simp [A,pow_succ]; ring

end PredictiveMemory.Cubic
