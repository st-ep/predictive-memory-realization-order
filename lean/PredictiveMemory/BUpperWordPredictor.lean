import PredictiveMemory.BUpperRegisterLayout

/-! The concrete register sources for the one-input conditional simulator. -/
noncomputable section
open Set Metric MeasureTheory
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

/-- Evaluate fixed chord features on the actual probability vector returned by
feedback. Neither the number of chord nodes nor the number of future tests adds
any evolving coordinate. -/
def momentTable {N D : ℕ} (feature : Fin D → Fin N → ℝ) : State N →L[ℝ] State D :=
  ContinuousLinearMap.pi fun k => ∑ i, feature k i • ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin N => ℝ) i

theorem momentTable_apply {N D : ℕ} (feature : Fin D → Fin N → ℝ) (z : State N) (k : Fin D) :
    momentTable feature z k = ∑ i, feature k i*z i := by
  simp [momentTable,ContinuousLinearMap.sum_apply]

def RegisterSource.eval {r D : ℕ} (s : RegisterSource r D) (z : State r) (moment : State D) (summary : State r) : ℝ :=
  match s with
  | .zero => 0
  | .one => 1
  | .previous j => z j
  | .moment k => moment k
  | .transfer j => summary j

/-- Each coarse or detailed higher word reads exactly one earlier word and
one arriving positive letter. A first detailed word reads the chord feedback
moment. Address zero instead samples that moment on its prestart gate. The
permanent rows read the fixed group-summary lookup on the copy gate. -/
def wordForcing {q B D h : ℕ} (gate : Control h → State (registerCount q B D))
    (mom : Control h × State (registerCount q B D) → State D)
    (summary : Control h × State (registerCount q B D) → State (registerCount q B D))
    (p : Control h × State (registerCount q B D) × Control 1) (i : Fin (registerCount q B D)) : ℝ :=
  let j := registerAddress.symm i
  (gate p.1 i * signedLetter (registerLetter j) p.2.2) *
    (registerSource j).eval p.2.1 (mom (p.1,p.2.1)) (summary (p.1,p.2.1))

private theorem lip_mul {X : Type*} [PseudoEMetricSpace X] {f g : X → ℝ}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) : LocallyLipschitz (fun x => f x * g x) :=
  (show ContDiff ℝ 1 (fun t : ℝ × ℝ => t.1*t.2) by fun_prop).locallyLipschitz.comp (hf.prodMk hg)

theorem wordForcing_regular {q B D h : ℕ} {gate : Control h → State (registerCount q B D)}
    (hg : LocallyLipschitz gate) {mom : Control h × State (registerCount q B D) → State D} (hm : LocallyLipschitz mom)
    {summary : Control h × State (registerCount q B D) → State (registerCount q B D)} (hs : LocallyLipschitz summary) :
    LocallyLipschitz (wordForcing gate mom summary) := by
  let r := registerCount q B D
  let X := Control h × State r × Control 1
  have hz : LocallyLipschitz (fun p : X => p.2.1) := LipschitzWith.prod_fst.locallyLipschitz.comp LipschitzWith.prod_snd.locallyLipschitz
  have hu : LocallyLipschitz (fun p : X => p.2.2) := LipschitzWith.prod_snd.locallyLipschitz.comp LipschitzWith.prod_snd.locallyLipschitz
  have harg := LipschitzWith.prod_fst.locallyLipschitz.prodMk hz
  apply locallyLipschitz_fin
  intro i
  let j := registerAddress.symm i
  let ev (i : Fin r) := (LipschitzWith.eval (α:=fun _ : Fin r => ℝ) i).locallyLipschitz
  have hrow : LocallyLipschitz (fun p : X => (registerSource j).eval p.2.1 (mom (p.1,p.2.1)) (summary (p.1,p.2.1))) := by
    cases registerSource j with
    | zero => exact LocallyLipschitz.const _
    | one => exact LocallyLipschitz.const _
    | previous k => exact (ev k).comp hz
    | moment k => exact (LipschitzWith.eval (α:=fun _ : Fin D => ℝ) k).locallyLipschitz.comp (hm.comp harg)
    | transfer k => exact (ev k).comp (hs.comp harg)
  exact lip_mul (lip_mul ((ev i).comp (hg.comp LipschitzWith.prod_fst.locallyLipschitz))
    ((signedLetter_lipschitz _).locallyLipschitz.comp hu)) hrow

/-- The simulator uses the chord library itself for its first-level moments,
and global measurable-input paths of the actual clocked register field. `gate`
and `decay` specify the schedule. In a copying row they agree throughout the
copy strip. The observation, estimate and summary tables have no private state. -/
theorem word_predictor {n q B D h : ℕ} {P : Ensemble n 1} {T : ℝ≥0} {a b : Past 1 T} {δ R : ℝ}
    (lib : ChordLibrary P δ a b) (feature : Fin D → Fin lib.N → ℝ) (hR : 0 ≤ R)
    {phase : ℝ → Control h} (hp : LocallyLipschitz phase)
    {gate decay : Control h → State (registerCount q B D)} (hg : LocallyLipschitz gate) (hd : LocallyLipschitz decay)
    (estimate : Control h × State (registerCount q B D) → State lib.J) (he : LocallyLipschitz estimate)
    (summary : Control h × State (registerCount q B D) → State (registerCount q B D)) (hs : LocallyLipschitz summary)
    (init : State (registerCount q B D)) (read : ℝ → State (registerCount q B D) → ℝ)
    (hr : Continuous (fun p : ℝ × State (registerCount q B D) => read p.1 p.2)) :
    let moments := fun y => momentTable feature (lib.weights (estimate y))
    let F := recorderVelocity phase R (wordForcing gate moments summary) decay
    ∃ (Z : Predictor (registerCount q B D+1) 1) (x : Input 1 → ℝ → State (registerCount q B D)),
      (∀ u, x u 0 = init) ∧ (∀ u T, MeasurableODE.Path (fun s y => F s y ((inputRep u).val s)) init T (x u)) ∧
      (∀ u t, Z.trajectory u t = Fin.cons t (x u t)) ∧ (∀ u t, Z.readout (Z.trajectory u t) = read t (x u t)) := by
  apply feedback_realization hR hp (wordForcing_regular hg _ hs) hd init read hr
  exact (momentTable feature).lipschitz.locallyLipschitz.comp (lib.regular.comp he)

end PredictiveMemory.Cubic
