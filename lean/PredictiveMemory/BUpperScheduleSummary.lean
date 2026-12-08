import PredictiveMemory.BUpperScheduleAccuracy

/-! An absolute bound for a group's summary law, also off the range of
accurately recorded data. Its size is controlled only by the decoded masses,
the analytic word budget and the actual cell durations. -/
noncomputable section
open Real Set
open scoped NNReal
namespace PredictiveMemory.Cubic

theorem Schedule.Grid.duration_le {B : ℕ} (G : Schedule.Grid B) (j : Fin 3) (i : Fin (2*B^2)) (t : ℝ) :
    (G.duration j i t:ℝ) ≤ G.h := mul_le_of_le_one_right G.h_pos.le (Upper.gateTrain_bounds ..).2

theorem scalarClip_nearer {R a y : ℝ} (ha : |a| ≤ R) : |scalarClip R y-a| ≤ |y-a| := by
  have fix : scalarClip R a=a := by
    rw [scalarClip,min_eq_left (abs_le.mp ha).2,max_eq_left (abs_le.mp ha).1]
  have e := (scalarClip_lip R).dist_le_mul y a
  simpa only [fix,Real.dist_eq,NNReal.coe_one,one_mul] using e

namespace WindowTables
open HistoryRow
variable {n q B D : ℕ} {P : Ensemble n 1} {δ h W σ : ℝ} {T : ℝ≥0} {a b : Past 1 T}
  {lib : ChordLibrary P δ a b} {feat : WindowFeatures lib D} {bank : PulseBank}
  (S : WindowTables (B:=B) (q:=q) feat bank h W σ)

theorem cellVariation_bound (hW : 0 ≤ W) (y : GroupArguments B q D) (i : Fin B)
    (hd : (y i).1.val ≤ h) : variation (S.cellCorrection i y) ≤ cellVariation q h W := by
  let d := durationNN (y i).1
  let p := fun w => S.laws.detail i w y
  let p₀ := S.laws.start i y
  let wgt := S.coarse.weight ((y i).1.val,(y i).2.1)
  let row := fun k => cellRow bank lib.history p p₀ (S.coarse.program k) d S.tick (S.quad k) q
  have gate := durationWeight_bounds (σ/40) (y i).1.val
  have eq (w : List (Fin 3)) (hw : w.length ≤ q) : p w =
      durationWeight (σ/40) (y i).1.val • S.detail.law ((y i).2.2.2 (encodeWord w hw)) := by
    simp only [p,CellTables.detail,WindowTables.laws,dif_pos hw]
  have hn w j : 0 ≤ p w j := by
    by_cases hw : w.length ≤ q
    · rw [eq w hw];exact mul_nonneg gate.1 ((S.detail.bounded _).1 j)
    · simp [p,CellTables.detail,hw]
  have hmass w (hw : List.length w=q) : ∑ j,p w j ≤ h^q := by
    rw [eq w hw.le]; simp only [Pi.smul_apply,smul_eq_mul,←Finset.mul_sum]
    exact (mul_le_of_le_one_left (Finset.sum_nonneg (fun j _ => (S.detail.bounded _).1 j)) gate.2).trans (S.detail.bounded _).2
  have rwgt : S.cellCorrection i y = combine wgt row := by
    unfold cellCorrection;rw [CellTables.eval_correction];rfl
  have wt k : 0 ≤ wgt k := S.coarse.nonneg _ _
  have hp : (d:ℝ)^q ≤ h^q := pow_le_pow_left₀ d.coe_nonneg hd q
  have per k : variation (row k) ≤ cellVariation q h W :=
    (S.rows k d p p₀ hn (S.start.bounded _).1 hmass (S.start.bounded _).2).1.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_le_add (le_refl _) hp) hW) (by positivity))
  rw [rwgt,variation_combine]
  simp only [abs_of_nonneg (wt _)]
  calc
    _ ≤ ∑ k,wgt k*cellVariation q h W := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (per k) (wt k)
    _ = _ := by rw [←Finset.sum_mul,show ∑ k,wgt k=1 from S.coarse.sum _,one_mul]

theorem groupSummary_bound (hW : 0 ≤ W) (y : GroupArguments B q D) (hd : ∀ i, (y i).1.val ≤ h)
    (s : Bool) (j : Fin D) : |S.laws.groupSummary lib feat.feature B s y j| ≤ (B:ℝ)*cellVariation q h W := by
  let r := LawRow.eval (S.laws.group P B) y
  let μ := fun sign => project lib.exactWeights sign r
  have hn s i : 0 ≤ μ s i := project_nonneg lib.exactWeights (fun _ i => lib.nonneg _ i) s r i
  have hp s : 0 ≤ ∑ i,μ s i := Finset.sum_nonneg fun i _ => hn s i
  have mass := project_variation lib.exactWeights (fun _ => lib.probability _) r
  have cap : variation r ≤ (B:ℝ)*cellVariation q h W := group_variation S.laws P y (fun i => S.cellVariation_bound hW y i (hd i))
  change (∑ i,μ true i)+(∑ i,μ false i)=variation r at mass
  change |momentTable feat.feature (μ s) j| ≤ _
  rw [momentTable_apply]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i,μ s i := by
      apply Finset.sum_le_sum;intro i _
      rw [abs_mul,abs_of_nonneg (hn s i)]
      exact mul_le_of_le_one_left (hn s i) (feat.bounded j i)
    _ ≤ _ := by cases s <;> linarith only [mass,cap,hp true,hp false]

end WindowTables
end PredictiveMemory.Cubic
