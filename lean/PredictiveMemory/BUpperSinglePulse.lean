import PredictiveMemory.BUpperFutureTest
import Mathlib.Analysis.Complex.RealDeriv

/-! A holomorphic scalar test after a genuine constant-input pulse. Its
complex derivative at duration zero is the physical directional derivative. -/
noncomputable section
open Set Filter Metric
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

def constantPulse {n : ℕ} (U : NormalizedUnit n 1) (x : Control n) (v : Control 1) (s : ℝ) :=
  U.trajectory x.val x.2 (inputOf (constantSignal v)) s

theorem scaled_pulse_derivative {n : ℕ} (U : NormalizedUnit n 1) (x : Control n) (v : Control 1)
    (c : ℝ) (hc : c ∈ Icc (0:ℝ) 1) {g : Upper.CState n → ℂ}
    (hg : DifferentiableAt ℂ g (Upper.complexify x.val)) :
    let a := fderiv ℂ g (Upper.complexify x.val) (Upper.complexify (U.field x.val v))
    HasDerivWithinAt (fun s : ℝ => g (Upper.complexify (constantPulse U x v (c*s)))) ((c:ℂ)*a) (Icc (0:ℝ) 1) 0 := by
  let X := constantPulse U x v
  have hX : X 0 = x.val := U.initial ..
  have hvel : HasDerivWithinAt X (U.field x.val v) (Icc (0:ℝ) 1) 0 := constant_velocity U v x.val x.2
  have harg : HasDerivWithinAt (fun s : ℝ => c*s) c (Icc (0:ℝ) 1) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul c).hasDerivWithinAt
  have hvel' := (show HasDerivWithinAt X (U.field x.val v) (Icc (0:ℝ) 1) (c*0) by rwa [mul_zero]).scomp
    (0:ℝ) harg (fun s hs => ⟨mul_nonneg hc.1 hs.1,(mul_le_of_le_one_right hc.1 hs.2).trans hc.2⟩)
  let L := LowerPulse.complexify n
  have hcmp := L.hasFDerivAt.comp_hasDerivWithinAt (0:ℝ) hvel'
  have hg' : HasFDerivAt g (fderiv ℂ g (Upper.complexify x.val)) (L (X (c*0))) := by
    simpa only [mul_zero,hX] using hg.hasFDerivAt
  have h := (hg'.restrictScalars ℝ).comp_hasDerivWithinAt (0:ℝ) hcmp
  change HasDerivWithinAt (fun s : ℝ => g (Upper.complexify (constantPulse U x v (c*s))))
    ((fderiv ℂ g (Upper.complexify x.val)) (L (c • U.field x.val v))) (Icc (0:ℝ) 1) 0 at h
  rw [L.map_smul,← Complex.coe_smul,map_smul,smul_eq_mul] at h
  exact h

/-- The same disk and duration bound work for every constant input and every
test holomorphic on the stated ball. The test can already be a differential
suffix of a genuine future output. -/
theorem pulse_derivative_chart {n : ℕ} (U : NormalizedUnit n 1) (x : Control n) (v : Control 1)
    {g : Upper.CState n → ℂ} {r c B : ℝ} (hr : 0 < r) (hr' : r ≤ 1/16)
    (hc : 0 < c) (hsize : c*480 ≤ r)
    (hg : DifferentiableOn ℂ g (ball (Upper.complexify x.val) (2*r)))
    (hb : ∀ z ∈ ball (Upper.complexify x.val) (2*r), ‖g z‖ ≤ B) :
    ∃ f : ℂ → ℂ, DiffContOnCl ℂ f (ball 0 1) ∧ (∀ z ∈ sphere (0:ℂ) 1, ‖f z‖ ≤ B) ∧
      (∀ s ∈ Icc (0:ℝ) 1, f (s:ℂ) = g (Upper.complexify (constantPulse U x v (c*s)))) ∧
      deriv f 0 = (c:ℂ)*fderiv ℂ g (Upper.complexify x.val) (Upper.complexify (U.field x.val v)) := by
  let W := ball (0:ℂ) 2
  let θ := fun p : ℂ => (c:ℂ)*p
  have hθ : DifferentiableOn ℂ θ W := differentiableOn_id.const_mul _
  have hlen (p : ℂ) (hp : p ∈ W) : ‖θ p‖ ≤ 2*c := by
    rw [show θ p = (c:ℂ)*p from rfl,norm_mul,Complex.norm_of_nonneg hc.le,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hp).le hc.le
  let Z := Upper.complexify x.val
  obtain ⟨Y,hY,hsol,htrace⟩ := pulse_chart_trace U (constantSignal v) (W:=W) isOpen_ball x hr hr'
    (show 0 ≤ 2*c by positivity) (show 2*c*120 ≤ r/2 by linarith) θ hθ hlen
    (fun _ => Z) (differentiableOn_const _) (fun _ _ => by simpa [Z] using (half_pos hr).le)
  let f := fun p => g (Y p 1)
  have hm (p : ℂ) (hp : p ∈ W) : Y p 1 ∈ ball Z (2*r) := ((hsol p hp 1).1).trans_lt (by linarith)
  have hd : DifferentiableOn ℂ f W := hg.comp (hY 1) hm
  have onUnit : closedBall (0:ℂ) 1 ⊆ W := closedBall_subset_ball (by norm_num)
  have trace (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : f s = g (Upper.complexify (constantPulse U x v (c*s))) := by
    have hsW : (s:ℂ) ∈ W := mem_ball_zero_iff.mpr ((Complex.norm_of_nonneg hs.1).trans_le hs.2 |>.trans_lt (by norm_num))
    have ht := htrace (s:ℂ) hsW x (c*s) (mul_nonneg hc.le hs.1) (by simp [θ]) rfl 1
    have hu : rescaledRaw (constantSignal v) 0 (c*s)⁻¹ = constantSignal v := rfl
    change g _ = _
    rw [ht]
    simp only [dilatedTrajectory,hu,constantPulse]
    norm_num
  refine ⟨f,⟨hd.mono (ball_subset_closedBall.trans onUnit),hd.continuousOn.mono (closure_ball_subset_closedBall.trans onUnit)⟩,
    fun p hp => hb _ (hm p (onUnit (sphere_subset_closedBall hp))),trace,?_⟩
  have hdiff := hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num) : (0:ℂ) ∈ W))
  have H₁ : HasDerivWithinAt (fun s : ℝ => f s) (deriv f 0) (Icc (0:ℝ) 1) 0 :=
    (show HasDerivAt f (deriv f 0) ((0:ℝ):ℂ) by simpa using hdiff.hasDerivAt).comp_ofReal.hasDerivWithinAt
  have H₂ := scaled_pulse_derivative U x v c ⟨hc.le,by linarith⟩
    (hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity))))
  have he := H₂.congr trace (trace 0 (by simp))
  exact (H₁.derivWithin (uniqueDiffOn_Icc_zero_one _ (by simp))).symm.trans (he.derivWithin (uniqueDiffOn_Icc_zero_one _ (by simp)))

end PredictiveMemory.Cubic
