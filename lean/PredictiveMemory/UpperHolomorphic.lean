import PredictiveMemory.UpperAnalytic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Derivatives of a bounded several-variable holomorphic function obtained by
differentiating a one-variable Cauchy integral in the base point. -/

noncomputable section
open Set Metric Complex MeasureTheory Filter
open scoped Topology Interval

namespace PredictiveMemory.Upper

abbrev CState (n : ℕ) := Fin n → ℂ

/-- Directional differentiation preserves holomorphy on each open set where
the given holomorphic function is bounded. This uses `DifferentiableOn ℂ`,
the regularity of the normalized extension in the model. -/
theorem holo_direction {n : ℕ} {S : Set (CState n)} (hS : IsOpen S)
    {f : CState n → ℂ} (hf : DifferentiableOn ℂ f S) {B : ℝ} (hb : ∀ z ∈ S, ‖f z‖ ≤ B)
    (v : CState n) (hv : ‖v‖ ≤ 1) :
    DifferentiableOn ℂ (fun z => fderiv ℂ f z v) S := by
  intro c hc
  obtain ⟨R, hR, hRS⟩ := Metric.isOpen_iff.mp hS c hc
  let r : ℝ := R/4
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : 3*r < R := by dsimp [r]; linarith
  let d (t : ℝ) : CState n := circleMap 0 r t • v
  let k (t : ℝ) : ℂ := (circleMap 0 r t * I) * (1 / (circleMap 0 r t)^2)
  have hcircle (t : ℝ) : circleMap 0 r t ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [norm_circleMap_zero, abs_of_pos hr]
    exact hr.ne'
  have kd : Continuous k := by dsimp [k]; fun_prop (disch := aesop)
  have dd : Continuous d := by dsimp [d]; fun_prop
  have dnorm (t : ℝ) : ‖d t‖ ≤ r := by
    simp only [d, norm_smul, norm_circleMap_zero, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hv
  have memS {x : CState n} (hx : x ∈ ball c r) {w : CState n} (hw : ‖w‖ ≤ r) : x+w ∈ S := by
    apply hRS
    apply (dist_triangle (x+w) x c).trans_lt
    rw [show dist (x+w) x = ‖w‖ by rw [dist_eq_norm]; simp]
    change dist x c < r at hx
    linarith
  let G (x : CState n) (t : ℝ) := k t * f (x + d t)
  let G' (t : ℝ) := k t • fderiv ℂ f (c + d t)
  let bnd (t : ℝ) := ‖k t‖*(2*B/r)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb c hc)
  have hGc {x : CState n} (hx : x ∈ ball c r) : Continuous (G x) := by
    apply kd.mul
    apply continuous_iff_continuousAt.mpr
    intro t
    change ContinuousAt (fun t => f (x+d t)) t
    exact ((hf.continuousOn.continuousAt (hS.mem_nhds (memS hx (dnorm t)))).comp (f := fun s : ℝ => x+d s)
      (continuous_const.add dd).continuousAt)
  have hG' : Measurable G' := by
    apply kd.measurable.smul
    exact (measurable_fderiv ℂ f).comp (continuous_const.add dd).measurable
  have hslope (t : ℝ) {x : CState n} (hx : x ∈ ball c r) :
      ‖G x t-G c t‖ ≤ bnd t * ‖x-c‖ := by
    have hcS := memS (mem_ball_self hr) (dnorm t)
    have subS : ball (c+d t) r ⊆ S := by
      intro z hz
      apply hRS
      refine (dist_triangle z (c+d t) c).trans_lt ?_
      change dist z (c+d t) < r at hz
      rw [show dist (c+d t) c = ‖d t‖ by rw [dist_eq_norm]; simp]
      linarith [dnorm t]
    have hmap : MapsTo f (ball (c+d t) r) (closedBall (f (c+d t)) (2*B)) := by
      intro z hz
      change dist _ _ ≤ _; rw [dist_eq_norm]
      apply (norm_sub_le _ _).trans
      linarith [hb z (subS hz), hb _ hcS]
    have hxd : x+d t ∈ ball (c+d t) r := by simpa using hx
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hf.mono subS) hmap hxd
    change ‖k t * f (x+d t) - k t * f (c+d t)‖ ≤ _
    rw [← mul_sub, norm_mul]
    change _ ≤ (‖k t‖ * (2*B/r))*‖x-c‖
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa [dist_eq_norm, add_sub_add_right_eq_sub] using h
  have hdiff (t : ℝ) : HasFDerivAt (fun x => G x t) (G' t) c := by
    have ht := (hf.differentiableAt (hS.mem_nhds (memS (mem_ball_self hr) (dnorm t)))).hasFDerivAt
    simpa [G, G', smul_eq_mul] using
      ((ht.comp c ((hasFDerivAt_id c).add_const (d t))).const_smul (k t))
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2*Real.pi))
  have hi {g : ℝ → ℝ} (hg : Continuous g) : Integrable g μ :=
    (hg.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  have hI := (hasFDerivAt_integral_of_dominated_loc_of_lip' (μ := μ) (𝕜 := ℂ)
    (F := G) (F' := G') (bound := bnd) (Metric.ball_mem_nhds c hr)
    (fun _ hx => (hGc hx).aestronglyMeasurable)
    (((hGc (mem_ball_self hr)).integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self)
    hG'.aestronglyMeasurable (.of_forall fun t x hx => hslope t hx)
    (hi (kd.norm.mul continuous_const)) (.of_forall hdiff)).2
  have eqF {x : CState n} (hx : x ∈ ball c r) :
      (∫ t, G x t ∂μ) = (2 * (Real.pi : ℂ) * I) * fderiv ℂ f x v := by
    let line (z : ℂ) := x + z • v
    have hl : Differentiable ℂ line := by dsimp [line]; fun_prop
    have hm : MapsTo line (closedBall (0:ℂ) r) S := by
      intro z hz
      apply memS hx
      rw [norm_smul]
      have hz' : ‖z‖ ≤ r := by simpa using hz
      exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans hz'
    have hC := (hf.comp hl.differentiableOn hm).deriv_eq_smul_circleIntegral hr
    have hline : HasDerivAt line v 0 := by
      simpa [line] using (((hasDerivAt_id (0:ℂ)).smul_const v).const_add x)
    have hFx : DifferentiableAt ℂ f x := hf.differentiableAt (hS.mem_nhds (hRS (by
      change dist x c < R; change dist x c < r at hx; linarith)))
    have hd : deriv (f ∘ line) 0 = fderiv ℂ f x v := by
      have hx0 : line 0 = x := by simp [line]
      have hfx : HasFDerivAt f (fderiv ℂ f x) (line 0) := by rw [hx0]; exact hFx.hasFDerivAt
      exact (hfx.comp_hasDerivAt 0 hline).deriv
    rw [hd] at hC
    simpa only [circleIntegral, Pi.smul_apply, smul_eq_mul, sub_zero,
      deriv_circleMap, Function.comp_apply, ← mul_assoc, intervalIntegral.integral_of_le
        (by positivity : 0 ≤ 2*Real.pi), μ, G, d, k, line] using hC
  let A : ℂ := 2 * (Real.pi:ℂ) * I
  have hA : A ≠ 0 := by dsimp [A]; exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  have event : (fun z => fderiv ℂ f z v) =ᶠ[𝓝 c] (fun z => A⁻¹ * ∫ t, G z t ∂μ) := by
    filter_upwards [ball_mem_nhds c hr] with x hx
    rw [eqF hx]
    change _ = A⁻¹ * (A * _)
    rw [inv_mul_cancel_left₀ hA]
  exact ((hI.differentiableAt.const_mul _).congr_of_eventuallyEq event).differentiableWithinAt

end PredictiveMemory.Upper
