import PredictiveMemory.BUpperCoarseLookup
import PredictiveMemory.UpperChain
import PredictiveMemory.LowerPulseFlow

/-! Propagation by a genuine dilated coarse input, including the zero-duration
limit and quantitative joint dependence on initial state and duration. -/
noncomputable section
open Set MeasureTheory Metric Filter Real
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

def dilatedTrajectory {n : ℕ} (U : NormalizedUnit n 1) (u : RawInput 1) (x : Control n) (d s : ℝ) : State n :=
  U.trajectory x.val x.property (inputOf (rescaledRaw u 0 d⁻¹)) (d*s)

theorem dilated_initial {n : ℕ} (U : NormalizedUnit n 1) (u : RawInput 1) (x : Control n) (d : ℝ) :
    dilatedTrajectory U u x d 0 = x.val := by simp [dilatedTrajectory,U.initial]

theorem dilated_mem {n : ℕ} (U : NormalizedUnit n 1) (u : RawInput 1) (x : Control n) {d s : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s) :
    dilatedTrajectory U u x d s ∈ cube n := U.invariant _ _ ⟨d*s,mul_nonneg hd hs⟩
      (by rw [U.initial]; exact x.property) (U.solves _ _ _ _)

/-- On unit normalized time the vector field is multiplied by the physical
duration. Both the integral and its integrability follow from the actual
normalized-unit law, for arbitrary measurable waveform and initial state. -/
theorem dilated_onCell {n : ℕ} (U : NormalizedUnit n 1) (u : RawInput 1) (x : Control n) {d : ℝ} (hd : 0 ≤ d) :
    let Y := dilatedTrajectory U u x d
    Upper.OnCell Y (fun s => d • U.field (Y s) (u.val s)) 0 1 := by
  rcases hd.eq_or_lt with e | hd
  · subst d
    have hv : dilatedTrajectory U u x 0 = fun _ => x.val := by funext s; simp [dilatedTrajectory,U.initial]
    simp only [hv,zero_smul]
    exact ⟨continuousOn_const,intervalIntegrable_const,fun _ _ => by simp⟩
  · let raw := rescaledRaw u 0 d⁻¹
    let X := U.trajectory x.val x.property (inputOf raw)
    let f (s : ℝ) := U.field (X s) (raw.val s)
    have H (s : ℝ) (hs : 0 ≤ s) : IntervalIntegrable f volume 0 (d*s) ∧
        X (d*s) = X 0 + ∫ t in (0:ℝ)..d*s, f t :=
      LowerPulse.raw_increment (w:=raw) (U.solves x.val x.property _) le_rfl (mul_nonneg hd.le hs)
    have hfi : IntervalIntegrable (fun s => f (d*s)) volume 0 1 := by
      simpa [hd.ne'] using (H 1 zero_le_one).1.comp_mul_left (c:=d)
    have he (s : ℝ) : f (d*s) = U.field (dilatedTrajectory U u x d s) (u.val s) := by
      change U.field (X (d*s)) (u.val (d⁻¹*(d*s)+0)) = U.field (X (d*s)) (u.val s)
      rw [←mul_assoc,inv_mul_cancel₀ hd.ne',one_mul,add_zero]
    have hcont := Replay.solves_continuousOn (U.solves x.val x.property (inputOf raw) ⟨d,hd.le⟩)
    refine ⟨hcont.comp (f:=fun s : ℝ => d*s) (by fun_prop) ?_,?_,fun t ht => ?_⟩
    · intro s hs; exact ⟨mul_nonneg hd.le hs.1,mul_le_of_le_one_right hd.le hs.2⟩
    · exact (hfi.smul d).congr (fun s _ => congrArg (d • ·) (he s))
    · change X (d*t) = X (d*0)+ _
      simp only [mul_zero]
      rw [(H t ht.1).2]
      apply congrArg (X 0 + ·)
      rw [←intervalIntegral.integral_congr (f:=fun s => d • f (d*s)) (fun s _ => congrArg (d • ·) (he s)),
        intervalIntegral.integral_smul,intervalIntegral.smul_integral_comp_mul_left,mul_zero]

/-- A common Lipschitz bound for every normalized coarse prefix. No regularity
of the waveform in time is needed. -/
theorem dilated_stability {n : ℕ} (U : NormalizedUnit n 1) (u : RawInput 1) (x y : Control n)
    {d e t : ℝ} (hd : d ∈ Icc (0:ℝ) 1) (he : e ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    dist (dilatedTrajectory U u x d t) (dilatedTrajectory U u y e t) ≤
      (dist x.val y.val + 340*|d-e|)*exp 340 := by
  let X := dilatedTrajectory U u x d
  let Y := dilatedTrajectory U u y e
  have hX := dilated_onCell U u x hd.1
  have hY := dilated_onCell U u y he.1
  have hvel (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      ‖d • U.field (X s) (u.val s)-e • U.field (Y s) (u.val s)‖ ≤ 340*(dist (X s) (Y s)+|d-e|) := by
    have hx := dilated_mem U u x hd.1 hs.1
    have hy := dilated_mem U u y he.1 hs.1
    have hl := U.clamped_regular.dist_le_mul (X s,u.val s) (Y s,u.val s)
    rw [show Upper.project (X s) = ⟨X s,hx⟩ from Upper.project_fix ⟨_,hx⟩,
        show Upper.project (Y s) = ⟨Y s,hy⟩ from Upper.project_fix ⟨_,hy⟩] at hl
    have hnorm : ‖U.field (Y s) (u.val s)‖ ≤ 40 := (Upper.field_norm U hy _).trans_eq (by norm_num)
    have hdist : ‖U.field (X s) (u.val s) - U.field (Y s) (u.val s)‖ ≤ 340 * dist (X s) (Y s) := by
      norm_num [Prod.dist_eq,← dist_eq_norm] at hl ⊢
      exact hl
    have halg {v w : State n} : d • v-e • w = d • (v-w) + (d-e) • w := by rw [smul_sub,sub_smul]; abel
    rw [halg]
    apply (norm_add_le ..).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hd.1]
    linarith only [(mul_le_of_le_one_left (norm_nonneg _) hd.2).trans hdist,
      mul_le_mul_of_nonneg_left hnorm (abs_nonneg (d-e)),abs_nonneg (d-e)]
  have H := Replay.trajectory_comparison (K:=340) (e:=fun _ => |d-e|) zero_le_one (by norm_num)
    hX.continuousOn hY.continuousOn hX.integrable hY.integrable intervalIntegrable_const
    (fun _ => abs_nonneg _) hX.eqn hY.eqn (.of_forall hvel) t ht
  simp only [dilated_initial,intervalIntegral.integral_const,sub_zero,one_smul] at H
  exact H.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [ht.2])) (by positivity))

end PredictiveMemory.Cubic
