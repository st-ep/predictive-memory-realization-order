import PredictiveMemory.BUpperAnalyticIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Holomorphy of uniformly bounded measurable-time integrals in all
initial-state coordinates. Slopes along a finite basis give measurable
operator derivatives. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology NNReal
namespace PredictiveMemory.Cubic

theorem vector_holomorphic_integral {S V E : Type*} [MeasurableSpace S] (μ : Measure S) [IsFiniteMeasure μ]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {W : Set V} (hW : IsOpen W) (F : V → S → E)
    (hmeas : ∀ z, AEStronglyMeasurable (F z) μ)
    (holo : ∀ s, DifferentiableOn ℂ (fun z => F z s) W)
    {C : ℝ} (hC : ∀ z ∈ W, ∀ s, ‖F z s‖ ≤ C) :
    DifferentiableOn ℂ (fun z => ∫ s, F z s ∂μ) W := by
  classical
  intro p hp
  obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp hW p hp
  let r := R/2
  have hr : 0 < r := half_pos hR
  have hs : ball p r ⊆ W := fun x hx => hball ((mem_ball.mp hx).trans (half_lt_self hR))
  let D (s : S) := fderiv ℂ (fun z => F z s) p
  have hD (s : S) : HasFDerivAt (fun z => F z s) (D s) p :=
    ((holo s).differentiableAt (hW.mem_nhds hp)).hasFDerivAt
  have hdr (v : V) : AEStronglyMeasurable (fun s => D s v) μ := by
    let line := fun t : ℂ => p+t • v
    have hl : HasDerivAt line v 0 := by simpa [line] using (((hasDerivAt_id (0:ℂ)).smul_const v).const_add p)
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℂ)) (f:=fun z s => slope (fun w => F (line w) s) 0 z)
    · intro z
      simpa only [slope_def_module] using ((hmeas (line z)).sub (hmeas (line 0))).const_smul ((z-0)⁻¹)
    · apply Eventually.of_forall
      intro s
      have H : HasFDerivAt (fun z => F z s) (D s) (line 0) := by simpa [line] using hD s
      exact (H.comp_hasDerivAt 0 hl).tendsto_slope
  let b := Module.finBasis ℂ V
  let L (i : Fin (Module.finrank ℂ V)) := ContinuousLinearMap.smulRightL ℂ V E ((b.coord i).toContinuousLinearMap)
  have hsum : D = ∑ i, fun s => L i (D s (b i)) := by
    funext s
    apply ContinuousLinearMap.ext
    intro z
    simp only [Finset.sum_apply,ContinuousLinearMap.sum_apply]
    change D s z = ∑ i, (b.repr z i) • D s (b i)
    simpa only [map_sum,map_smul] using congrArg (D s) (b.sum_repr z).symm
  have hmeasD : AEStronglyMeasurable D μ := by
    rw [hsum]
    exact Finset.aestronglyMeasurable_sum _ fun i _ => (L i).continuous.comp_aestronglyMeasurable (hdr _)
  let K := 2*(|C|+1)/r
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hLip (s : S) : LipschitzOnWith (Real.nnabs K) (fun x => F x s) (ball p r) := by
    apply (convex_ball p r).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜:=ℂ)
      (fun x hx => (holo s).differentiableAt (hW.mem_nhds (hs hx)))
    intro x hx
    have hbt : ball x r ⊆ W := by
      intro y hy
      exact hball ((dist_triangle y x p).trans_lt (by linarith only [mem_ball.mp hy,mem_ball.mp hx,show r=R/2 from rfl]))
    have hmap : MapsTo (fun y => F y s) (ball x r) (closedBall (F x s) (2*(|C|+1))) := by
      intro y hy
      change dist (F y s) (F x s) ≤ _
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith only [hC y (hbt hy) s,hC x (hs hx) s,le_abs_self C])
    change ‖fderiv ℂ (fun x => F x s) x‖ ≤ (Real.nnabs K:ℝ)
    rw [Real.coe_nnabs,abs_of_nonneg hK]
    exact Complex.norm_fderiv_le_div_of_mapsTo_ball ((holo s).mono hbt) hmap hr
  have hI := Integrable.mono' (integrable_const C) (hmeas p) (Eventually.of_forall fun s => hC p hp s)
  exact (hasFDerivAt_integral_of_dominated_loc_of_lip (μ:=μ) (F:=F) (F':=D) (bound:=fun _ => K)
    (ball_mem_nhds p hr) (.of_forall hmeas) hI hmeasD (.of_forall hLip) (integrable_const _) (.of_forall hD)).2.differentiableAt.differentiableWithinAt

end PredictiveMemory.Cubic
