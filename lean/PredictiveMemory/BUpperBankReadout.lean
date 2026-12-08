import PredictiveMemory.BUpperRegisterLookups
import PredictiveMemory.BUpperScheduleGrid
import PredictiveMemory.BUpperPrestartSlot

/-! The bank reads its permanent signed moment pairs and the actual stored
coarse words. The group target reads only the current alternating details
and its own coarse words. There are no additional evolving coordinates. -/
noncomputable section
open Set Finset Metric
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

variable {q B D n : ℕ}

theorem regular_fin_family {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {K : ℕ}
    (f : X → Fin K → Y) (h : ∀ i, LocallyLipschitz fun x => f x i) : LocallyLipschitz f := by
  classical
  intro x
  choose C S hS hC using fun i => h i x
  refine ⟨Finset.univ.sup C,⋂ i,S i,Filter.iInter_mem.mpr hS,?_⟩
  intro a ha b hb
  apply edist_pi_le_iff.mpr
  intro i
  exact (hC i (mem_iInter.mp ha i) (mem_iInter.mp hb i)).trans
    (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ i))) bot_le)

abbrev BankArguments (q B D : ℕ) := (Fin (2*B^2) → unitInterval) × State (registerCount q B D)

def groupArguments (j : Fin 3) (g : Fin (2*B)) (x : BankArguments q B D) : GroupArguments B q D := fun i =>
  let l := Schedule.Grid.cell g i
  let d := Schedule.Grid.detail g i
  (x.1 l,coarseRegisterView (j,l) x.2,(fun k => x.2 (prestartAddress (j,d) k)),fun w k => x.2 (detailAddress (j,d) k w))

theorem groupArguments_regular (j : Fin 3) (g : Fin (2*B)) : LocallyLipschitz (groupArguments (q:=q) (D:=D) j g) := by
  apply regular_fin_family
  intro i
  let l := Schedule.Grid.cell g i
  let d := Schedule.Grid.detail g i
  have cellDuration := (LipschitzWith.eval (α:=fun _ : Fin (2*B^2) => unitInterval) l).locallyLipschitz
  have ev (k : Fin (registerCount q B D)) := (LipschitzWith.eval (α:=fun _ : Fin (registerCount q B D) => ℝ) k).locallyLipschitz
  apply (cellDuration.comp LipschitzWith.prod_fst.locallyLipschitz).prodMk
  apply ((coarseRegisterView_regular (j,l)).comp LipschitzWith.prod_snd.locallyLipschitz).prodMk
  exact (locallyLipschitz_fin _ (fun k => (ev (prestartAddress (j,d) k)).comp LipschitzWith.prod_snd.locallyLipschitz)).prodMk
    (regular_fin_family _ (fun w => locallyLipschitz_fin _ (fun k => (ev (detailAddress (j,d) k w)).comp LipschitzWith.prod_snd.locallyLipschitz)))

def ProgramLaw.restrict {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (m : ProgramLaw X) (f : Y → X)
    (hf : LocallyLipschitz f) : ProgramLaw Y :=
  ⟨m.N,m.program,fun i => m.weight i ∘ f,fun i => (m.regular i).comp hf,fun i y => m.nonneg i (f y),
    fun y => m.probability (f y),m.duration ∘ f,m.duration_regular.comp hf⟩

def summaryVector (j : Fin 3) (g : Fin (2*B)) (s : Bool) (x : BankArguments q B D) : State D :=
  fun k => x.2 (registerAddress (.inr (.inr ((j,g,s),k))))

theorem summaryVector_regular (j : Fin 3) (g : Fin (2*B)) (s : Bool) :
    LocallyLipschitz (summaryVector (q:=q) (D:=D) j g s) :=
  locallyLipschitz_fin _ fun k => (LipschitzWith.eval _).locallyLipschitz.comp LipschitzWith.prod_snd.locallyLipschitz

namespace LawRow
variable {X : Type*} [PseudoMetricSpace X] {P : Ensemble n 1}

def atoms {N : ℕ} (p : X → State N) (hp : LocallyLipschitz p) (node : Fin N → History 1) : LawRow P X :=
  combine (fun i x => p x i) (fun i => (LipschitzWith.eval i).locallyLipschitz.comp hp)
    (fun i => atom (fun _ => node i) (LocallyLipschitz.const _))

theorem eval_atoms {N : ℕ} (p : X → State N) (hp : LocallyLipschitz p) (node : Fin N → History 1) (x : X) :
    eval (atoms (P:=P) p hp node) x = HistoryRow.atoms (p x) node := by rw [atoms,eval_combine]; rfl

@[simp] theorem eval_append (r s : LawRow P X) (x : X) : eval (r++s) x = eval r x ++ eval s x := List.map_append

end LawRow

namespace CellTables
variable {N : ℕ}

def bankProgram (T : CellTables q N D) (j : Fin 3) (g : Fin (2*B)) (i : Fin B) : ProgramLaw (BankArguments q B D) :=
  (T.programLaw i).restrict (groupArguments j g) (groupArguments_regular j g)

def stored (P : Ensemble n 1) (T : CellTables q N D) (decode : State D → State N) (hd : LocallyLipschitz decode)
    (j : Fin 3) (g : Fin (2*B)) : LawRow P (BankArguments q B D) :=
  let one (s : Bool) := LawRow.atoms (P:=P) (decode ∘ summaryVector (q:=q) j g s) (hd.comp (summaryVector_regular j g s)) T.node
  one true ++ LawRow.scale (fun _ => -1) (LocallyLipschitz.const _) (one false)

def bank (P : Ensemble n 1) (T : CellTables q N D) (B : ℕ) (rest : History 1)
    (decode : State D → State N) (hd : LocallyLipschitz decode) (j : Fin 3) : LawRow P (BankArguments q B D) :=
  (List.finRange (2*B)).foldl (fun r g => LawRow.propagate r (List.ofFn (T.bankProgram j g)) ++ T.stored P decode hd j g)
    (LawRow.atom (fun _ => rest) (LocallyLipschitz.const _))

theorem eval_stored (P : Ensemble n 1) (T : CellTables q N D) (decode : State D → State N) (hd : LocallyLipschitz decode)
    (j : Fin 3) (g : Fin (2*B)) (x : BankArguments q B D) :
    LawRow.eval (T.stored P decode hd j g) x = HistoryRow.atoms (decode (summaryVector j g true x)) T.node ++
      HistoryRow.scale (-1) (HistoryRow.atoms (decode (summaryVector j g false x)) T.node) := by
  simp only [stored,LawRow.eval_append,LawRow.eval_scale,LawRow.eval_atoms,Function.comp_apply]

def bankValue (P : Ensemble n 1) (T : CellTables q N D) (B : ℕ) (rest : History 1)
    (decode : State D → State N) (hd : LocallyLipschitz decode) (j : Fin 3) (τ : Observation 1) (x : BankArguments q B D) : ℝ :=
  HistoryRow.read (LawRow.eval (T.bank P B rest decode hd j) x) (test P τ)

theorem bankValue_regular (P : Ensemble n 1) (T : CellTables q N D) (B : ℕ) (rest : History 1)
    (decode : State D → State N) (hd : LocallyLipschitz decode) (j : Fin 3) (τ : Observation 1) :
    LocallyLipschitz (T.bankValue P B rest decode hd j τ) := LawRow.regular_read _ _

end CellTables
end PredictiveMemory.Cubic
