import PredictiveMemory.BUpperFeedback
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Glue the parameter charts along the real interval. If two disks
overlap, their midpoint lies in both disks, and a nontrivial real interval
in the overlap gives the uniqueness of the complex continuations. -/
noncomputable section
open Set Metric Complex
open scoped Topology
namespace PredictiveMemory.Cubic

private theorem chord_charts_agree {ρ : ℝ} (g : unitInterval → ℂ) (chart : unitInterval → ℂ → ℂ)
    (hol : ∀ p : unitInterval, DifferentiableOn ℂ (chart p) (ball (p.val : ℂ) ρ))
    (trace : ∀ p q : unitInterval, (q.val : ℂ) ∈ ball (p.val : ℂ) ρ → chart p q.val = g q)
    (p q : unitInterval) {z : ℂ} (hp : z ∈ ball (p.val : ℂ) ρ) (hq : z ∈ ball (q.val : ℂ) ρ) :
    chart p z = chart q z := by
  wlog order : p.val ≤ q.val generalizing p q
  · exact (this q p hq hp (le_of_not_ge order)).symm
  rcases eq_or_lt_of_le order with same|h
  · have : p = q := Subtype.ext same
    rw [this]
  let m := (p.val+q.val)/2
  have dreal (a b : ℝ) : dist (a:ℂ) (b:ℂ) = |a-b| := Complex.isometry_ofReal.dist_eq _ _ |>.trans (Real.dist_eq ..)
  have hd : q.val - p.val < 2*ρ := by
    have htri := dist_triangle (q.val:ℂ) z (p.val:ℂ)
    rw [dreal,abs_of_nonneg (sub_nonneg.mpr order),dist_comm (q.val:ℂ) z] at htri
    linarith [mem_ball.mp hp, mem_ball.mp hq]
  have mp : p.val < m := by dsimp [m]; linarith
  have mq : m < q.val := by dsimp [m]; linarith
  have nearp : m-p.val < ρ := by dsimp [m]; linarith
  have nearq : q.val-m < ρ := by dsimp [m]; linarith
  let U := ball (p.val:ℂ) ρ ∩ ball (q.val:ℂ) ρ
  have inside (s : ℝ) (hs : m ≤ s) (hsq : s ≤ q.val) (hsρ : s-p.val < ρ) :
      (s:ℂ) ∈ U := by
    constructor
    · simpa only [mem_ball,dreal,abs_of_nonneg (sub_nonneg.mpr (mp.le.trans hs))] using hsρ
    · rw [mem_ball,dreal,abs_of_nonpos (sub_nonpos.mpr hsq)]
      linarith
  have ihp := (hol p).analyticOnNhd isOpen_ball
  have ihq := (hol q).analyticOnNhd isOpen_ball
  apply (ihp.mono inter_subset_left).eqOn_of_preconnected_of_mem_closure (ihq.mono inter_subset_right)
    ((convex_ball (p.val:ℂ) ρ).inter (convex_ball (q.val:ℂ) ρ)).isPreconnected
    (inside m le_rfl mq.le nearp) _ ⟨hp,hq⟩
  apply Metric.mem_closure_iff.mpr
  intro ε he
  let a := min ε (min (q.val-m) (ρ-(m-p.val)))/2
  have ha : 0 < a := half_pos (lt_min he (lt_min (sub_pos.mpr mq) (sub_pos.mpr nearp)))
  have small : a < ε := by have := min_le_left ε (min (q.val-m) (ρ-(m-p.val))); dsimp [a] at *; linarith
  have hq' : m+a ≤ q.val := by
    have hb := (min_le_right ε (min (q.val-m) (ρ-(m-p.val)))).trans (min_le_left _ _)
    dsimp [a] at *; linarith
  have hp' : m+a-p.val < ρ := by
    have hb := (min_le_right ε (min (q.val-m) (ρ-(m-p.val)))).trans (min_le_right _ _)
    dsimp [a] at *; linarith
  let s : unitInterval := ⟨m+a,⟨by linarith [p.property.1],hq'.trans q.property.2⟩⟩
  have hs := inside (m+a) (by linarith) hq' hp'
  refine ⟨(s.val:ℂ),⟨(trace p s hs.1).trans (trace q s hs.2).symm,?_⟩,?_⟩
  · change (s.val:ℂ) ≠ (m:ℂ)
    exact_mod_cast (show s.val ≠ m by dsimp [s]; linarith)
  · rw [dreal]
    dsimp only [s]
    rw [abs_of_nonpos (by linarith : m-(m+a) ≤ 0)]
    linarith

theorem glue_chord_balls {ρ : ℝ} (hρ : 0 < ρ) (g : unitInterval → ℂ)
    (chart : unitInterval → ℂ → ℂ)
    (hol : ∀ p : unitInterval, DifferentiableOn ℂ (chart p) (ball (p.val : ℂ) ρ))
    (bound : ∀ p : unitInterval, ∀ z ∈ ball (p.val : ℂ) ρ, ‖chart p z‖ ≤ 20)
    (trace : ∀ p q : unitInterval, (q.val : ℂ) ∈ ball (p.val : ℂ) ρ → chart p q.val = g q) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (⋃ p : unitInterval, ball (p.val : ℂ) ρ) ∧
      (∀ z ∈ ⋃ p : unitInterval, ball (p.val : ℂ) ρ, ‖F z‖ ≤ 20) ∧ ∀ p : unitInterval, F p.val = g p := by
  classical
  let F := fun z : ℂ => if h : ∃ p : unitInterval, z ∈ ball (p.val:ℂ) ρ then chart h.choose z else 0
  have eqn (p : unitInterval) : EqOn F (chart p) (ball (p.val:ℂ) ρ) := by
    intro z hz
    have hit : ∃ q : unitInterval, z ∈ ball (q.val:ℂ) ρ := ⟨p,hz⟩
    dsimp only [F]
    rw [dif_pos hit]
    exact chord_charts_agree g chart hol trace _ p hit.choose_spec hz
  refine ⟨F,?_,?_,?_⟩
  · apply (differentiableOn_iUnion_iff_of_isOpen (fun _ => isOpen_ball)).mpr
    intro p
    exact (hol p).congr (eqn p)
  · intro z hz
    obtain ⟨p,hp⟩ := mem_iUnion.mp hz
    rw [eqn p hp]
    exact bound p z hp
  · intro p
    rw [eqn p (mem_ball_self hρ)]
    exact trace p p (mem_ball_self hρ)

end PredictiveMemory.Cubic
