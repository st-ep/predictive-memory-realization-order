import PredictiveMemory.BUpperComplexField
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Holomorphy of a bounded integral with arbitrary measurable time
dependence. Difference quotients supply measurability of the derivative. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal
namespace PredictiveMemory.Cubic

theorem holomorphic_integral {S E : Type*} [MeasurableSpace S] (μ : Measure S) [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {W : Set ℂ} (hW : IsOpen W) (F : ℂ → S → E)
    (hmeas : ∀ z, AEStronglyMeasurable (F z) μ)
    (holo : ∀ s, DifferentiableOn ℂ (fun z => F z s) W)
    {C : ℝ} (hC : ∀ z ∈ W, ∀ s, ‖F z s‖ ≤ C) :
    DifferentiableOn ℂ (fun z => ∫ s, F z s ∂μ) W := by
  intro p hp
  obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp hW p hp
  let r := R/2
  have hr : 0 < r := half_pos hR
  have hsub : ball p r ⊆ W := fun y hy => hball ((mem_ball.mp hy).trans (half_lt_self hR))
  let D (z : ℂ) (s : S) := deriv (fun w => F w s) z
  have hD (z) (hz : z ∈ W) (s) : HasDerivAt (fun w => F w s) (D z s) z :=
    ((holo s).differentiableAt (hW.mem_nhds hz)).hasDerivAt
  have hmeasD : AEStronglyMeasurable (D p) μ := by
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] p) (f:=fun z s => slope (fun w => F w s) p z)
    · intro z
      simpa only [slope_def_module] using (hmeas z |>.sub (hmeas p)).const_smul ((z-p)⁻¹)
    · exact .of_forall fun s => (hD p hp s).tendsto_slope
  have hbound (z) (hz : z ∈ ball p r) (s) : ‖D z s‖ ≤ 2*C/r := by
    have hzW : ball z r ⊆ W := by
      intro y hy
      apply hball
      change dist y p < _
      exact (dist_triangle y z p).trans_lt (by linarith [mem_ball.mp hz,mem_ball.mp hy,show r=R/2 from rfl])
    apply Complex.norm_deriv_le_div_of_mapsTo_ball ((holo s).mono hzW) _ hr
    intro y hy
    change dist (F y s) (F z s) ≤ _
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hC y (hzW hy) s,hC z (hsub hz) s])
  have hI : Integrable (F p) μ := Integrable.mono' (integrable_const C) (hmeas p)
    (.of_forall fun s => hC p hp s)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=F) (F':=D) (bound:=fun _ => 2*C/r)
    (ball_mem_nhds p hr) (.of_forall hmeas) hI hmeasD (.of_forall fun s z hz => hbound z hz s)
    (integrable_const _) (.of_forall fun s z hz => hD z (hsub hz) s)).2.differentiableAt.differentiableWithinAt

end PredictiveMemory.Cubic
