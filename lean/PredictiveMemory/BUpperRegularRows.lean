import PredictiveMemory.BUpperParametricHistories
import PredictiveMemory.BUpperCellRows

/-! Finite labelled rows evaluated by fixed locally Lipschitz lookup laws.
Their cardinality is part of the law and contributes no evolving coordinate. -/
noncomputable section
open Set Finset Metric
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

variable {n : ℕ} {P : Ensemble n 1} {X : Type*} [PseudoMetricSpace X]

structure RegularLabel (P : Ensemble n 1) (X : Type*) [PseudoMetricSpace X] where
  weight : X → ℝ
  history : X → History 1
  regular_weight : LocallyLipschitz weight
  regular_history : RegularHistory P history

abbrev LawRow (P : Ensemble n 1) (X : Type*) [PseudoMetricSpace X] := List (RegularLabel P X)

namespace LawRow

def eval (r : LawRow P X) (x : X) : HistoryRow := r.map (fun a => (a.weight x,a.history x))

private theorem prod_regular {f g : X → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x => f x*g x) :=
  (show ContDiff ℝ 1 (fun t : ℝ × ℝ => t.1*t.2) by fun_prop).locallyLipschitz.comp (hf.prodMk hg)

def atom (c : X → History 1) (hc : RegularHistory P c) : LawRow P X :=
  [⟨fun _ => 1,c,LocallyLipschitz.const _,hc⟩]

def scale (f : X → ℝ) (hf : LocallyLipschitz f) (r : LawRow P X) : LawRow P X :=
  r.map (fun (a : RegularLabel P X) => {
    weight := fun x => f x*a.weight x
    history := a.history
    regular_weight := prod_regular (f:=f) (g:=a.weight) hf a.regular_weight
    regular_history := a.regular_history
  })

theorem eval_scale (f : X → ℝ) (hf : LocallyLipschitz f) (r : LawRow P X) (x : X) :
    eval (scale f hf r) x = HistoryRow.scale (f x) (eval r x) := by simp [eval,scale,HistoryRow.scale,Function.comp_def]

def combine {N : ℕ} (f : Fin N → X → ℝ) (hf : ∀ i, LocallyLipschitz (f i)) (r : Fin N → LawRow P X) : LawRow P X :=
  (List.ofFn (fun i => scale (f i) (hf i) (r i))).flatten

theorem eval_combine {N : ℕ} (f : Fin N → X → ℝ) (hf : ∀ i, LocallyLipschitz (f i))
    (r : Fin N → LawRow P X) (x : X) :
    eval (combine f hf r) x = HistoryRow.combine (fun i => f i x) (fun i => eval (r i) x) := by
  have e (l : List (LawRow P X)) : eval l.flatten x = (l.map (fun z => eval z x)).flatten := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.flatten_cons,List.map_cons,eval,List.map_append] at ih ⊢; rw [ih]
  simp only [combine,HistoryRow.combine,e,List.map_ofFn,Function.comp_def,eval_scale]

def appendFixed (r : LawRow P X) (b : Upper.Block 1) : LawRow P X :=
  r.map (fun a => ⟨a.weight,fun x => appendBlock (a.history x) b,a.regular_weight,a.regular_history.append_fixed b⟩)

def appendPrefix (r : LawRow P X) (u : RawInput 1) (d : X → unitInterval)
    (hd : LocallyLipschitz d) (s : unitInterval) : LawRow P X :=
  r.map (fun a => ⟨a.weight,fun x => appendBlock (a.history x) (prefixBlock u (d x) s),a.regular_weight,
    a.regular_history.append_prefix u hd s⟩)

theorem eval_appendPrefix (r : LawRow P X) (u : RawInput 1) (d : X → unitInterval)
    (hd : LocallyLipschitz d) (s : unitInterval) (x : X) :
    eval (appendPrefix r u d hd s) x = HistoryRow.pushBlock (prefixBlock u (d x) s) (eval r x) := by
  simp [eval,appendPrefix,HistoryRow.pushBlock,Function.comp_def]

theorem regular_read (r : LawRow P X) (τ : Observation 1) :
    LocallyLipschitz (fun x => HistoryRow.read (eval r x) (test P τ)) := by
  induction r with
  | nil => exact LocallyLipschitz.const _
  | cons a r ih =>
    exact (prod_regular a.regular_weight (a.regular_history.test_regular τ)).add ih

theorem regular_projection {δ : ℝ} {T : ℝ≥0} {a b : Past 1 T} (lib : ChordLibrary P δ a b)
    (r : LawRow P X) (sign : Bool) :
    LocallyLipschitz (fun x => HistoryRow.project lib.exactWeights sign (eval r x)) := by
  apply locallyLipschitz_fin
  intro i
  induction r with
  | nil => exact LocallyLipschitz.const _
  | cons h r ih =>
    have hw : LocallyLipschitz (fun x => HistoryRow.signMass sign (h.weight x)) := by
      cases sign
      · exact h.regular_weight.neg.max_const 0
      · exact h.regular_weight.max_const 0
    exact (prod_regular hw ((LipschitzWith.eval i).locallyLipschitz.comp (h.regular_history.weights lib))).add ih

theorem regular_summary {δ : ℝ} {T : ℝ≥0} {a b : Past 1 T} (lib : ChordLibrary P δ a b)
    {D : ℕ} (φ : Fin D → Fin lib.N → ℝ) (r : LawRow P X) (sign : Bool) :
    LocallyLipschitz (fun x => momentTable φ (HistoryRow.project lib.exactWeights sign (eval r x))) :=
  (momentTable φ).lipschitz.locallyLipschitz.comp (regular_projection lib r sign)

def pulse (A : PulseBank) (w : List (Fin 2)) (c : X → History 1) (hc : RegularHistory P c) : LawRow P X :=
  match w with
  | [] => atom c hc
  | j::v => combine (fun l _ => probeSign j l) (fun _ => LocallyLipschitz.const _) (fun l =>
      combine (fun i _ => A.weight i) (fun _ => LocallyLipschitz.const _) (fun i =>
        pulse A v (fun x => appendBlock (c x) (A.block l i)) (hc.append_fixed _)))

theorem eval_pulse (A : PulseBank) (w : List (Fin 2)) (c : X → History 1) (hc : RegularHistory P c) (x : X) :
    eval (pulse A w c hc) x = HistoryRow.pulse A w (c x) := by
  induction w generalizing c with
  | nil => rfl
  | cons j w ih => simp only [pulse,HistoryRow.pulse,eval_combine,ih]

end LawRow
end PredictiveMemory.Cubic
