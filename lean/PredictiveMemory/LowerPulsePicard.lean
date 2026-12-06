import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-! Analytic parameter dependence for contractive Picard equations in a complex
Banach space. The radius, contraction bound and parameter domain are explicit. -/

noncomputable section
open Set Metric Filter
open scoped Topology NNReal ContDiff
namespace PredictiveMemory.LowerPulse

/-- On each parameter in the prescribed open domain the actual Picard fixed
point stays in the ball, and varies jointly analytically in all parameters.
The proof applies the analytic Banach implicit function theorem to y−A(p,y). -/
theorem analytic_picard {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {W : Set P} (hW : IsOpen W)
    (A : P × E → E) {r : ℝ} (hr : 0 < r) {K : ℝ≥0} (hK : K < 1)
    (hmap : ∀ p ∈ W, ∀ x ∈ closedBall (0:E) r, A (p,x) ∈ ball 0 r)
    (hlip : ∀ p ∈ W, LipschitzOnWith K (fun x => A (p,x)) (closedBall (0:E) r))
    (hA : ∀ p ∈ W, ∀ x ∈ ball (0:E) r, AnalyticAt ℂ A (p,x)) :
    ∃ y : P → E, AnalyticOnNhd ℂ y W ∧ ∀ p ∈ W, y p ∈ ball (0:E) r ∧ A (p,y p) = y p := by
  classical
  let B := closedBall (0:E) r
  letI : Nonempty B := ⟨⟨0,by simpa [B] using hr.le⟩⟩
  letI : CompleteSpace B := isClosed_closedBall.isComplete.completeSpace_coe
  let T (p : P) (hp : p ∈ W) (x : B) : B := ⟨A (p,x.val),ball_subset_closedBall (hmap p hp x.val x.property)⟩
  have hc (p : P) (hp : p ∈ W) : ContractingWith K (T p hp) :=
    ⟨hK,LipschitzWith.of_dist_le_mul fun x y => (hlip p hp).dist_le_mul _ x.property _ y.property⟩
  let y (p : P) := if hp : p ∈ W then ((hc p hp).fixedPoint (T p hp)).val else 0
  have hy (p : P) (hp : p ∈ W) : y p ∈ ball (0:E) r ∧ A (p,y p) = y p := by
    let a := (hc p hp).fixedPoint (T p hp)
    have e : A (p,a.val) = a.val := congrArg Subtype.val (hc p hp).fixedPoint_isFixedPt.eq
    have h := hmap p hp a.val a.property
    rw [e] at h
    simpa only [y,dif_pos hp] using And.intro h e
  refine ⟨y,?_,hy⟩
  intro p hp
  let x := y p
  have hxy := hy p hp
  let f := fun a : P × E => a.2 - A a
  let D := fderiv ℂ A (p,x)
  let L := D.comp (ContinuousLinearMap.inr ℂ P E)
  have hd := (hA p hp x hxy.1).differentiableAt.hasFDerivAt
  have hpar : HasFDerivAt (fun b => A (p,b)) L x := hd.comp x (hasFDerivAt_prodMk_right p x)
  have hN := norm_fderiv_le_of_lipschitzOn ℂ (closedBall_mem_nhds_of_mem hxy.1) (hlip p hp)
  rw [hpar.fderiv] at hN
  have hunit : IsUnit (1-L) := isUnit_one_sub_of_norm_lt_one (hN.trans_lt hK)
  let Df := ContinuousLinearMap.snd ℂ P E - D
  have himp : IsContDiffImplicitAt ω f Df (p,x) := by
    refine ⟨(hasFDerivAt_snd.sub hd),contDiffAt_snd.sub (hA p hp x hxy.1).contDiffAt,?_,by simp⟩
    have hcomp : Df.comp (ContinuousLinearMap.inr ℂ P E) = 1-L := by ext z; rfl
    rw [hcomp]
    exact ContinuousLinearMap.isUnit_iff_bijective.mp hunit
  let g := himp.implicitFunction
  have hg : AnalyticAt ℂ g p := himp.contDiffAt_implicitFunction.analyticAt
  have hg0 : g p = x := himp.eventually_implicitFunction_apply_eq.self_of_nhds rfl
  have hball : ∀ᶠ a in 𝓝 p, g a ∈ ball (0:E) r :=
    hg.continuousAt (isOpen_ball.mem_nhds (hg0.symm ▸ hxy.1))
  apply hg.congr
  filter_upwards [hW.mem_nhds hp,himp.apply_implicitFunction,hball] with a ha hf hg
  have he : g a = A (a,g a) := by
    change g a - A (a,g a) = x - A (p,x) at hf
    rw [hxy.2,sub_self] at hf
    exact sub_eq_zero.mp hf
  have H := (hlip a ha).dist_le_mul (g a) (ball_subset_closedBall hg) (y a)
    (ball_subset_closedBall (hy a ha).1)
  change dist (A (a,g a)) (A (a,y a)) ≤ _ at H
  rw [← he,(hy a ha).2] at H
  apply dist_eq_zero.mp
  have hk : (K:ℝ)<1 := hK
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr hk) (lt_of_le_of_ne dist_nonneg (Ne.symm h))]
end PredictiveMemory.LowerPulse
