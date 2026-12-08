import PredictiveMemory.BUpperRecorderWords
import PredictiveMemory.UpperClock

/-! Autonomous realization of feedback register laws with bounded lookups.
The clock runs without bound, and the lookups see a bounded vector of gate
and phase values calculated from it. Copy and idle damping act on the full
register value. -/
noncomputable section
open Set Metric MeasureTheory
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

def clipRegister {r : ℕ} (R : ℝ) (z : State r) : State r := fun i => max (min (z i) R) (-R)

theorem clipRegister_lipschitz {r : ℕ} (R : ℝ) : LipschitzWith 1 (clipRegister (r:=r) R) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  simpa only [NNReal.coe_one,one_mul] using (((LipschitzWith.eval (α:=fun _ : Fin r => ℝ) i).min_const R).max_const (-R)).dist_le_mul x y

theorem clipRegister_bound {r : ℕ} {R : ℝ} (hR : 0 ≤ R) (z : State r) : ‖clipRegister R z‖ ≤ R := by
  apply (pi_norm_le_iff_of_nonneg hR).mpr
  intro i
  exact abs_le.mpr ⟨le_max_right _ _,max_le (min_le_right _ _) (by linarith)⟩

theorem clipRegister_fix {r : ℕ} {R : ℝ} {z : State r} (hz : ‖z‖ ≤ R) : clipRegister R z = z := by
  ext i
  have h := abs_le.mp ((norm_le_pi_norm z i).trans hz)
  exact (by simp [clipRegister,min_eq_left h.2,max_eq_left h.1])

private theorem compactControl (m : ℕ) : CompactSpace (Control m) := by
  apply isCompact_iff_compactSpace.mp
  have h : cube m = closedBall 0 1 := by
    ext w; simp [cube,mem_closedBall,pi_norm_le_iff_of_nonneg zero_le_one,Real.norm_eq_abs]
  rw [h]; exact isCompact_closedBall _ _

private theorem mul_regular {X : Type*} [PseudoEMetricSpace X] {f g : X → ℝ}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) : LocallyLipschitz (fun x => f x * g x) :=
  (show ContDiff ℝ 1 (fun t : ℝ × ℝ => t.1*t.2) by fun_prop).locallyLipschitz.comp (hf.prodMk hg)

/-- Finite-dimensional forcing, including feedback from the stored state.
`phase t` contains only fixed functions of the evolving clock. The scalar
decay acts directly on each evolving register, even if its value is outside
the compact lookup domain. -/
def recorderVelocity {h r : ℕ} (phase : ℝ → Control h) (R : ℝ)
    (force : Control h × State r × Control 1 → State r) (decay : Control h → State r)
    (t : ℝ) (z : State r) (u : Control 1) : State r := fun i =>
  force (phase t,clipRegister R z,u) i - decay (phase t) i * z i

/-- Construct an actual one-input predictor for the register velocity, including a
single clock coordinate. Every bounded phase and every input, register lookup,
coordinatewise decay and continuous readout is part of the fixed simulator law. -/
theorem feedback_realization {h r : ℕ} {R : ℝ} (hR : 0 ≤ R) {phase : ℝ → Control h}
    (hphase : LocallyLipschitz phase) {force : Control h × State r × Control 1 → State r}
    (hforce : LocallyLipschitz force) {decay : Control h → State r} (hdecay : LocallyLipschitz decay)
    (z₀ : State r) (g : ℝ → State r → ℝ) (hg : Continuous fun p : ℝ × State r => g p.1 p.2) :
    ∃ (Z : Predictor (r+1) 1) (x : Input 1 → ℝ → State r), (∀ u, x u 0 = z₀) ∧
      (∀ u T, MeasurableODE.Path (fun s y => recorderVelocity phase R force decay s y ((inputRep u).val s)) z₀ T (x u)) ∧
      (∀ u t, Z.trajectory u t = Fin.cons t (x u t)) ∧ (∀ u t, Z.readout (Z.trajectory u t) = g t (x u t)) := by
  letI : CompactSpace (Control h) := compactControl h
  letI : CompactSpace (Control 1) := compactControl 1
  let K := (univ : Set (Control h)) ×ˢ closedBall (0:State r) R ×ˢ (univ : Set (Control 1))
  have hk : IsCompact K := isCompact_univ.prod ((isCompact_closedBall _ _).prod isCompact_univ)
  obtain ⟨C,hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk hforce.locallyLipschitzOn
  obtain ⟨A,hA⟩ := isCompact_univ.bddAbove_image hdecay.continuous.norm.continuousOn
  let D : ℝ≥0 := ⟨max A 0,le_max_right _ _⟩
  let X := ℝ × State r × Control 1
  have hgate : LocallyLipschitz (fun p : X => phase p.1) := hphase.comp LipschitzWith.prod_fst.locallyLipschitz
  have hz : LocallyLipschitz (fun p : X => p.2.1) := LipschitzWith.prod_fst.locallyLipschitz.comp LipschitzWith.prod_snd.locallyLipschitz
  have hu : LocallyLipschitz (fun p : X => p.2.2) := LipschitzWith.prod_snd.locallyLipschitz.comp LipschitzWith.prod_snd.locallyLipschitz
  have H := hforce.comp (hgate.prodMk (((clipRegister_lipschitz R).locallyLipschitz.comp hz).prodMk hu))
  apply Upper.clocked_realization _ _ (C+D) _ z₀ g hg
  · apply locallyLipschitz_fin
    intro i
    let ev := (LipschitzWith.eval (α:=fun _ : Fin r => ℝ) i).locallyLipschitz
    exact (ev.comp H).sub (mul_regular (ev.comp (hdecay.comp hgate)) (ev.comp hz))
  · intro t u
    have hmem (z : State r) : (phase t,clipRegister R z,u) ∈ K :=
      ⟨mem_univ _,mem_closedBall_zero_iff.mpr (clipRegister_bound hR z),mem_univ _⟩
    have hdec : ‖decay (phase t)‖ ≤ D := (hA ⟨phase t,mem_univ _,rfl⟩).trans (le_max_left _ _)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hF := hC.dist_le_mul _ (hmem x) _ (hmem y)
    simp only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,max_eq_left dist_nonneg] at hF
    have hd : dist (clipRegister R x) (clipRegister R y) ≤ dist x y := by simpa using (clipRegister_lipschitz R).dist_le_mul x y
    apply (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).mpr
    intro i
    change dist (_ - decay (phase t) i * x i) (_ - decay (phase t) i * y i) ≤ _
    apply (dist_sub_sub_le ..).trans
    have hmul (b s t : ℝ) : dist (b*s) (b*t) = ‖b‖*dist s t := by rw [Real.dist_eq,←mul_sub,abs_mul,Real.dist_eq,Real.norm_eq_abs]
    rw [hmul]
    have hP := (dist_le_pi_dist (force (phase t,clipRegister R x,u)) (force (phase t,clipRegister R y,u)) i).trans hF
    have hB := (norm_le_pi_norm (decay (phase t)) i).trans hdec
    exact (add_le_add (hP.trans (mul_le_mul_of_nonneg_left hd C.2))
      (mul_le_mul hB (dist_le_pi_dist x y i) dist_nonneg D.2)).trans_eq (by rw [NNReal.coe_add,add_mul])

end PredictiveMemory.Cubic
