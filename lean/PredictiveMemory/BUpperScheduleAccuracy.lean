import PredictiveMemory.BUpperScheduleRestart
import PredictiveMemory.BUpperBankCell

/-! The complete bank error ledger for its actual coarse programs, the
chosen group's snapshot, the two physical signed summaries, and the
actual elapsed time. All constants here are absolute output errors. -/
noncomputable section
open Real Set
open scoped NNReal
namespace PredictiveMemory.Cubic.WindowTables
open HistoryRow
variable {n q B D : ℕ} {P : Ensemble n 1} {δ h W σ : ℝ} {T : ℝ≥0} {a b : Past 1 T}
  {lib : ChordLibrary P δ a b} {feat : WindowFeatures lib D} {bank : PulseBank}
  (S : WindowTables (B:=B) (q:=q) feat bank h W σ)

theorem snapshot_mix (x : BankArguments q B D) (y : GroupArguments B q D) (j : Fin 3) (g : Fin (2*B)) (i : Fin B)
    (hd : (y i).1=x.1 (Schedule.Grid.cell g i))
    (hz : (y i).2.1=coarseRegisterView (j,Schedule.Grid.cell g i) x.2) :
    S.cellMix i y=(S.laws.bankProgram j g i).eval x := by
  let F (d : unitInterval) (z : State (4^q)) : CoarseMixture :=
    ⟨S.coarse.N,fun k => prefixBlock (S.coarse.program k) d 1,S.coarse.weight (d.val,z),
      S.coarse.nonneg _,S.coarse.sum _⟩
  change F (y i).1 (y i).2.1 = F _ _
  exact congrArg₂ F hd hz

theorem stored_error (hδ : 0 ≤ δ) (g : Fin (2*B)) (j : Fin 3)
    (x : BankArguments q B D) (y : GroupArguments B q D)
    (hv : ∀ i, variation (S.cellCorrection i y) ≤ cellVariation q h W)
    (he : ∀ sign, dist (summaryVector j g sign x)
      (S.laws.groupSummary lib feat.feature B sign y) ≤ S.summary.radius) (τ : Observation 1) :
    |read (LawRow.eval (S.laws.group P B) y) (test P τ) -
      read (LawRow.eval (S.laws.stored P S.summary.law S.summary.regular j g) x) (test P τ)| ≤
      12*δ*((B:ℝ)*cellVariation q h W)+2*σ := by
  let r := LawRow.eval (S.laws.group P B) y
  let μ := fun sign => project lib.exactWeights sign r
  have pos (s i) : 0 ≤ μ s i := project_nonneg lib.exactWeights (fun _ i => lib.nonneg _ i) s r i
  have mass (s) : 0 ≤ ∑ i, μ s i := Finset.sum_nonneg (fun i _ => pos s i)
  have part := project_variation lib.exactWeights (fun c => lib.probability _) r
  have bound : variation r ≤ (B:ℝ)*cellVariation q h W := group_variation S.laws P y hv
  have cap (s) : ∑ i, μ s i ≤ (B:ℝ)*cellVariation q h W := by
    change (∑ i,μ true i)+(∑ i,μ false i)=variation r at part
    cases s <;> linarith only [part,bound,mass true,mass false]
  let row := fun s => S.summary.law (summaryVector j g s x)
  have dec s ξ := S.summary.accurate ⟨μ s,⟨pos s,cap s⟩⟩ (summaryVector j g s x) (he s) ξ
  have e := compressed_group lib hδ r row (fun s ξ => dec s ξ) τ
  rw [CellTables.eval_stored,read_append,read_scale,read_atoms,read_atoms,neg_one_mul,←sub_eq_add_neg]
  exact e.trans (add_le_add (mul_le_mul_of_nonneg_left bound (show 0 ≤ 12*δ by positivity)) (le_refl (2*σ)))

theorem bank_accuracy (G : Schedule.Grid B) (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (j : Fin 3) (k : ℕ) (t : ℝ≥0)
    (ht : (t:ℝ) ∈ Icc (G.start j k) (G.start j k+2*G.H))
    (hage : G.start j k=0 ∨ G.H/2 ≤ (t:ℝ)-G.start j k)
    (u : Input 1) (rest : History 1) (hr : ∀ i, (jointReached P rest i).val=0)
    (x : BankArguments q B D) (hx : ∀ i, x.1 i=G.duration j i t)
    (y : Fin (2*B) → GroupArguments B q D)
    (hm : ∀ g i, S.cellMix i (y g)=(S.laws.bankProgram j g i).eval x)
    (hcell : ∀ g i, variation (S.cellCorrection i (y g)) ≤ cellVariation q h W ∧
      ∀ τ, let a := G.cut j k t (Schedule.Grid.cell g i).val
      |test P τ (appendBlock (currentHistory u a) (G.actualBlock j k t u (Schedule.Grid.cell g i))) -
       (read (push (S.cellMix i (y g)) [(1,currentHistory u a)]) (test P τ)+
        read (S.cellCorrection i (y g)) (test P τ))| ≤ correctionCharge n q h δ W σ)
    (summary : ∀ g sign, dist (summaryVector j g sign x)
      (S.laws.groupSummary lib feat.feature B sign (y g)) ≤ S.summary.radius) (τ : Observation 1) :
    |test P τ (currentHistory u t) - S.laws.bankValue P B rest S.summary.law S.summary.regular j τ x| ≤
      2*(B:ℝ)^2*windowCellCharge n q h δ W σ σ + 160*sqrt n*exp (-G.H/4) := by
  let c := currentHistory u (G.cut j k t 0)
  have α := G.bank_from_true S.laws P S.summary.law S.summary.regular j k t ht u x y hm
    (fun g i => (hcell g i).2) (fun g => S.stored_error hδ g j x (y g) (fun i => (hcell g i).1) (summary g)) τ
  have ρ := G.restart S.laws P S.summary.law S.summary.regular j k t ht hage x hx u rest hr τ
  apply (abs_sub_le _ (S.laws.bankValue P B c S.summary.law S.summary.regular j τ x) _).trans
  apply add_le_add _ ρ
  apply α.trans
  rw [←correctionCharge_eq]
  have b1 : 1 ≤ (B:ℝ) := by exact_mod_cast G.B_pos
  have bs := mul_le_mul_of_nonneg_right b1 hσ
  have eb : 2*σ ≤ (B:ℝ)*(3*σ) := by nlinarith only [bs,hσ]
  nlinarith only [mul_le_mul_of_nonneg_left eb (show 0 ≤ 2*(B:ℝ) by positivity)]

end PredictiveMemory.Cubic.WindowTables
