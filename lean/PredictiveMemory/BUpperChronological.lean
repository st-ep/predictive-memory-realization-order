import PredictiveMemory.BUpperFutureTest

/-! Fundamental chronological identity for a general bounded analytic
future-test chart along a genuine measurable-input trajectory. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal
namespace PredictiveMemory.Cubic

theorem inner_chart_lipschitz {n : ℕ} {c : Upper.CState n} {r B : ℝ} (hr : 0 < r)
    {g : Upper.CState n → ℂ} (hg : DifferentiableOn ℂ g (ball c (2*r)))
    (hb : ∀ z ∈ ball c (2*r), ‖g z‖ ≤ B) :
    ∃ K : ℝ≥0, LipschitzOnWith K g (ball c r) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb c (mem_ball_self (by positivity)))
  refine ⟨⟨2*B/r,by positivity⟩,?_⟩
  have hs : ball c r ⊆ ball c (2*r) := ball_subset_ball (by linarith)
  apply (convex_ball c r).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜:=ℂ)
    (fun z hz => hg.differentiableAt (isOpen_ball.mem_nhds (hs hz)))
  intro z hz
  have sub : ball z r ⊆ ball c (2*r) := fun y hy =>
    (dist_triangle y z c).trans_lt (by linarith only [mem_ball.mp hy,mem_ball.mp hz])
  apply Complex.norm_fderiv_le_div_of_mapsTo_ball (hg.mono sub) _ hr
  intro y hy
  change dist _ _ ≤ _
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [hb y (sub hy),hb z (hs hz)])

/-- Chain rule integrated on an actual unit path. The scalar function may
be any local holomorphic continuation of a subsequent future observation. -/
theorem chronological_identity {n : ℕ} (U : NormalizedUnit n 1) (c : Control n)
    {g : Upper.CState n → ℂ} {r B : ℝ} (hr : 0 < r) (hsize : 2*r ≤ 1/4)
    (hg : DifferentiableOn ℂ g (ball (Upper.complexify c.val) (2*r)))
    (hb : ∀ z ∈ ball (Upper.complexify c.val) (2*r), ‖g z‖ ≤ B)
    {u : Input 1} {x : ℝ → State n} {T : ℝ≥0} (hx : SolvesThrough U.field u x T)
    (hc : ∀ s ∈ Icc (0:ℝ) T, x s ∈ cube n)
    (hnear : ∀ s ∈ Icc (0:ℝ) T, Upper.complexify (x s) ∈ ball (Upper.complexify c.val) r) :
    (g (Upper.complexify (x T))).re = (g (Upper.complexify (x 0))).re +
      ∑ j : Fin 2, ∫ s in (0:ℝ)..T, Upper.channel ((inputRep u).val s) j *
        (Upper.derivAlong U j g (Upper.complexify (x s))).re := by
  let C := Upper.complexify c.val
  let X := fun s => Upper.complexify (x s)
  let G := fun s => (g (X s)).re
  let f := fun (j : Fin 2) s => Upper.channel ((inputRep u).val s) j * (Upper.derivAlong U j g (X s)).re
  have hlip := (LowerPulse.complexify n).lipschitz.comp_lipschitzOnWith (Upper.path_lipschitz U hx hc)
  obtain ⟨K,hK⟩ := inner_chart_lipschitz hr hg hb
  have hac : AbsolutelyContinuousOnInterval G 0 T := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval
    rw [uIcc_of_le T.coe_nonneg]
    exact Complex.reCLM.lipschitz.comp_lipschitzOnWith (hK.comp hlip hnear)
  have hI (j : Fin 2) : IntervalIntegrable (f j) volume 0 T := by
    apply Upper.channel_mul_integrable
    apply ContinuousOn.intervalIntegrable_of_Icc T.2
    have H := (word_ball_bound U c [j] (r:=r) (δ:=r) hr hr (by simpa [two_mul] using hsize)
      (by simpa [two_mul] using hg) (by simpa [two_mul] using hb)).1
    exact Complex.continuous_re.comp_continuousOn (H.continuousOn.comp hlip.continuousOn hnear)
  have hd : ∀ᵐ t : ℝ, t ∈ Icc (0:ℝ) T → HasDerivAt G (∑ j, f j t) t := by
    filter_upwards [Upper.path_ae_deriv U hx] with t ht hm
    have mem : X t ∈ ball C (2*r) := (mem_ball.mp (hnear t hm)).trans (by linarith)
    have derivG := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (((hg.differentiableAt (isOpen_ball.mem_nhds mem)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (ht hm))
    exact (Upper.deriv_field U (hc t hm) ((inputRep u).val t) g) ▸ derivG
  have e : (∫ t in (0:ℝ)..T, deriv G t) = ∫ t in (0:ℝ)..T, ∑ j, f j t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hd] with t ht hm
    exact (ht (by simpa [uIcc_of_le T.2] using uIoc_subset_uIcc hm)).deriv
  rw [intervalIntegral.integral_finset_sum (fun j _ => hI j)] at e
  exact eq_add_of_sub_eq' (hac.integral_deriv_eq_sub.symm.trans e)

end PredictiveMemory.Cubic
