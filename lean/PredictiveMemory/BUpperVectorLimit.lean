import PredictiveMemory.BUpperAnalyticIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Weierstrass convergence on complex normed spaces. The Schwarz estimate
controls the Fréchet derivatives on an interior ball. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PredictiveMemory.Cubic

theorem uniform_limit_holomorphic {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {W : Set V} (hW : IsOpen W) (f : ℕ → V → E) (g : V → E)
    (hf : ∀ k, DifferentiableOn ℂ (f k) W) (hlim : TendstoUniformlyOn f g atTop W) :
    DifferentiableOn ℂ g W := by
  classical
  intro p hp
  obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp hW p hp
  let r := R/2
  have hr : 0 < r := half_pos hR
  let S := ball p r
  have hs : S ⊆ W := fun y hy => hball ((mem_ball.mp hy).trans (half_lt_self hR))
  have hb (x : V) (hx : x ∈ S) : ball x r ⊆ W := by
    intro y hy
    exact hball ((dist_triangle y x p).trans_lt (by linarith only [mem_ball.mp hy,mem_ball.mp hx,show r=R/2 from rfl]))
  let D := fun k => fderiv ℂ (f k)
  have H (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ S, dist (D m x) (D n x) < ε := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hlim) (ε*r/8) (by positivity))
    refine ⟨N,fun m hm n hn x hx => ?_⟩
    let F := fun z => f m z - f n z
    have hdiff (y : V) (hy : y ∈ W) : ‖F y‖ ≤ ε*r/4 := by
      have hab := dist_triangle_left (f m y) (f n y) (g y)
      change ‖f m y-f n y‖ ≤ _
      rw [← dist_eq_norm]
      linarith only [hab,hN m hm y hy,hN n hn y hy]
    have hF : DifferentiableOn ℂ F (ball x r) := ((hf m).sub (hf n)).mono (hb x hx)
    have hmap : MapsTo F (ball x r) (closedBall (F x) (ε*r/2)) := by
      intro y hy
      change dist (F y) (F x) ≤ _
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith only [hdiff y (hb x hx hy),hdiff x (hs hx)])
    have h := Complex.norm_fderiv_le_div_of_mapsTo_ball hF hmap hr
    have hD : fderiv ℂ F x = D m x - D n x :=
      fderiv_fun_sub ((hf m).differentiableAt (hW.mem_nhds (hs hx))) ((hf n).differentiableAt (hW.mem_nhds (hs hx)))
    rw [hD,← dist_eq_norm] at h
    exact h.trans_lt ((div_lt_iff₀ hr).mpr (by nlinarith only [mul_pos hε hr]))
  have hC := Metric.uniformCauchySeqOn_iff.mpr H
  have hconv (x : S) : ∃ d, Tendsto (fun k => D k x.val) atTop (𝓝 d) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := H ε hε
    exact ⟨N,fun m hm n hn => hN m hm n hn x.val x.2⟩
  choose d hd using hconv
  let F' (x : V) := if hx : x ∈ S then d ⟨x,hx⟩ else 0
  have ht (x : V) (hx : x ∈ S) : Tendsto (fun k => D k x) atTop (𝓝 (F' x)) := by
    simpa only [F',dif_pos hx] using hd ⟨x,hx⟩
  exact (hasFDerivAt_of_tendstoUniformlyOn (s:=S) isOpen_ball (hC.tendstoUniformlyOn_of_tendsto ht)
    (fun k _ hx => ((hf k).differentiableAt (hW.mem_nhds (hs hx))).hasFDerivAt)
    (fun x hx => hlim.tendsto_at (hs hx)) (mem_ball_self hr)).differentiableAt.differentiableWithinAt

end PredictiveMemory.Cubic
