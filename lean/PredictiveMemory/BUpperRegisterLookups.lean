import PredictiveMemory.BUpperGroupLaws
import PredictiveMemory.BUpperDurationLookup
import PredictiveMemory.BUpperCoarseSlot

/-! Fixed evaluation of the group correction from its cell durations and the
coarse, prestart and detailed register rows. Its domain excludes permanent
summary registers, so their gain cannot enter its continuity modulus. -/
noncomputable section
open Set Finset Metric
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

abbrev CellArguments (q D : ℕ) := unitInterval × (State (4^q) × (State D × (WordAddress q → State D)))
abbrev GroupArguments (B q D : ℕ) := Fin B → CellArguments q D

structure ProgramTable (q : ℕ) where
  N : ℕ
  program : Fin N → RawInput 1
  weight : ℝ × State (4^q) → State N
  regular : LocallyLipschitz weight
  nonneg : ∀ x i, 0 ≤ weight x i
  sum : ∀ x, ∑ i, weight x i=1

structure CellTables (q N D : ℕ) where
  sampler : PulseBank
  coarse : ProgramTable q
  K : ℕ
  tick : Fin K → unitInterval
  quadrature : Fin coarse.N → List (Fin 3) → State K
  node : Fin N → History 1
  startDecode : State D → State N
  startRegular : LocallyLipschitz startDecode
  detailDecode : State D → State N
  detailRegular : LocallyLipschitz detailDecode
  durationCutoff : ℝ

namespace CellTables
variable {q N D B n : ℕ}

private theorem coe_unit_regular : LocallyLipschitz (fun d : unitInterval => d.val) :=
  (show LipschitzWith 1 (fun d : unitInterval => d.val) from
    LipschitzWith.of_dist_le_mul (fun _ _ => by simp [Subtype.dist_eq])).locallyLipschitz

def programLaw (T : CellTables q N D) (i : Fin B) : ProgramLaw (GroupArguments B q D) where
  N := T.coarse.N
  program := T.coarse.program
  weight := fun k y => T.coarse.weight ((y i).1.val,(y i).2.1) k
  regular := fun k => (LipschitzWith.eval k).locallyLipschitz.comp (T.coarse.regular.comp
    (((coe_unit_regular.comp LipschitzWith.prod_fst.locallyLipschitz).prodMk
      (LipschitzWith.prod_fst.locallyLipschitz.comp LipschitzWith.prod_snd.locallyLipschitz)).comp (LipschitzWith.eval i).locallyLipschitz))
  nonneg := fun _ _ => T.coarse.nonneg _ _
  probability := fun _ => T.coarse.sum _
  duration := fun y => (y i).1
  duration_regular := LipschitzWith.prod_fst.locallyLipschitz.comp (LipschitzWith.eval i).locallyLipschitz

def start (T : CellTables q N D) (i : Fin B) (y : GroupArguments B q D) : State N := T.startDecode (y i).2.2.1

theorem start_regular (T : CellTables q N D) (i : Fin B) : LocallyLipschitz (T.start i) :=
  T.startRegular.comp (LipschitzWith.prod_fst.locallyLipschitz.comp (LipschitzWith.prod_snd.locallyLipschitz.comp
    (LipschitzWith.prod_snd.locallyLipschitz.comp (LipschitzWith.eval i).locallyLipschitz)))

def detail (T : CellTables q N D) (i : Fin B) (w : List (Fin 3)) (y : GroupArguments B q D) : State N :=
  if hw : w.length ≤ q then durationWeight T.durationCutoff (y i).1.val • T.detailDecode ((y i).2.2.2 (encodeWord w hw)) else 0

theorem detail_regular (T : CellTables q N D) (i : Fin B) (w : List (Fin 3)) : LocallyLipschitz (T.detail i w) := by
  unfold detail
  by_cases hw : w.length ≤ q
  · simp only [dif_pos hw]
    let e : GroupArguments B q D → ℝ := fun y => durationWeight T.durationCutoff (y i).1.val
    have he : LocallyLipschitz e := (durationWeight_regular _).comp (coe_unit_regular.comp
      (LipschitzWith.prod_fst.locallyLipschitz.comp (LipschitzWith.eval i).locallyLipschitz))
    let f : GroupArguments B q D → State N := fun y => T.detailDecode ((y i).2.2.2 (encodeWord w hw))
    have hf : LocallyLipschitz f := T.detailRegular.comp ((LipschitzWith.eval _).locallyLipschitz.comp
      (LipschitzWith.prod_snd.locallyLipschitz.comp (LipschitzWith.prod_snd.locallyLipschitz.comp
        (LipschitzWith.prod_snd.locallyLipschitz.comp (LipschitzWith.eval i).locallyLipschitz))))
    exact (show ContDiff ℝ 1 (fun p : ℝ × State N => p.1 • p.2) by fun_prop).locallyLipschitz.comp (he.prodMk hf)
  · simp only [dif_neg hw]
    exact LocallyLipschitz.const _

def correction (P : Ensemble n 1) (T : CellTables q N D) (i : Fin B) : LawRow P (GroupArguments B q D) :=
  let m := T.programLaw i
  LawRow.combine m.weight m.regular (fun k => LawRow.branches (fun w =>
    LawRow.detailed T.sampler T.node (T.detail i w) (T.detail_regular i w) w ++
    LawRow.scale (fun _ => -1) (LocallyLipschitz.const _) (LawRow.gridCoarse T.sampler T.node (T.start i) (T.start_regular i)
      (m.program k) m.duration m.duration_regular T.tick (T.quadrature k w) w)) q [])

theorem eval_correction (P : Ensemble n 1) (T : CellTables q N D) (i : Fin B) (y : GroupArguments B q D) :
    LawRow.eval (correction P T i) y = HistoryRow.combine (fun k => (T.programLaw i).weight k y) (fun k =>
      HistoryRow.cellRow T.sampler T.node (fun w => T.detail i w y) (T.start i y)
        (T.coarse.program k) (durationNN (y i).1) T.tick (T.quadrature k) q) := by
  have e (r s : LawRow P (GroupArguments B q D)) : LawRow.eval (r++s) y = LawRow.eval r y ++ LawRow.eval s y :=
    List.map_append
  simp only [correction,LawRow.eval_combine,LawRow.eval_branches,e,LawRow.eval_detailed,LawRow.eval_scale,
    LawRow.eval_gridCoarse,HistoryRow.cellRow,programLaw]

def group (P : Ensemble n 1) (T : CellTables q N D) (B : ℕ) : LawRow P (GroupArguments B q D) :=
  LawRow.accumulate [] (List.ofFn (fun i : Fin B => (T.programLaw i,correction P T i)))

def groupSummary {δ : ℝ} {P : Ensemble n 1} {T₀ : ℝ≥0} {a b : Past 1 T₀} (lib : ChordLibrary P δ a b)
    (φ : Fin D → Fin lib.N → ℝ) (T : CellTables q lib.N D) (B : ℕ) (sign : Bool) (y : GroupArguments B q D) : State D :=
  momentTable φ (HistoryRow.project lib.exactWeights sign (LawRow.eval (group P T B) y))

theorem groupSummary_regular {δ : ℝ} {P : Ensemble n 1} {T₀ : ℝ≥0} {a b : Past 1 T₀} (lib : ChordLibrary P δ a b)
    (φ : Fin D → Fin lib.N → ℝ) (T : CellTables q lib.N D) (B : ℕ) (sign : Bool) :
    LocallyLipschitz (groupSummary lib φ T B sign) :=
  LawRow.regular_summary lib φ (group P T B) sign

end CellTables
end PredictiveMemory.Cubic
