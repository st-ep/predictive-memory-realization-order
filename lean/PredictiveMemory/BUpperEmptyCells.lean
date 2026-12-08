import PredictiveMemory.BUpperBankCell
import PredictiveMemory.BUpperBankReadout

/-! Zero-duration cells contribute no correction even if old detailed rows
are still present. This gives an exact zero tracking target when a group starts. -/
noncomputable section
open Set Finset Metric Real
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

namespace HistoryRow

theorem variation_nonneg (r : HistoryRow) : 0 ≤ variation r := by
  induction r with
  | nil => exact le_rfl
  | cons a r ih => exact add_nonneg (abs_nonneg _) ih

theorem read_of_variation_zero (r : HistoryRow) (hr : variation r=0) (f : History 1 → ℝ) : read r f=0 := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    change |a.1| + variation r=0 at hr
    have hzero := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (variation_nonneg r)).mp hr
    change a.1*f a.2 + read r f = 0
    rw [abs_eq_zero.mp hzero.1,ih hzero.2,zero_mul,add_zero]

theorem project_of_variation_zero {N : ℕ} (r : HistoryRow) (hr : variation r=0) (p : History 1 → State N) (sign : Bool) :
    project p sign r=0 := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    change |a.1| + variation r=0 at hr
    have hzero := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (variation_nonneg r)).mp hr
    funext i
    simp only [project,abs_eq_zero.mp hzero.1,ih hzero.2,signMass,neg_zero,ite_self,max_self,zero_mul,zero_add]

theorem fold_variation_zero {X : Type*} (m : X → CoarseMixture) (r : X → HistoryRow) (l : List X)
    (hr : ∀ i ∈ l, variation (r i)=0) (s : HistoryRow) (hs : variation s=0) :
    variation (l.foldl (fun s i => push (m i) s ++ r i) s)=0 := by
  induction l generalizing s with
  | nil => exact hs
  | cons a l ih =>
    rw [List.foldl_cons]
    exact ih (fun i hi => hr i (List.mem_cons_of_mem _ hi)) _ (by rw [variation_append,variation_push,hs,hr _ List.mem_cons_self,add_zero])

end HistoryRow

namespace CellTables
variable {n q D N B : ℕ}

theorem correction_zero (P : Ensemble n 1) (S : CellTables q N D) (hq : 0 < q)
    (i : Fin B) (y : GroupArguments B q D) (hd : (y i).1=0) :
    HistoryRow.variation (LawRow.eval (S.correction P i) y)=0 := by
  rw [eval_correction,HistoryRow.variation_combine]
  apply Finset.sum_eq_zero
  intro k _
  apply mul_eq_zero_of_right
  apply le_antisymm _ (HistoryRow.variation_nonneg _)
  apply (HistoryRow.variation_branches _ q [] (M:=0) _).trans_eq (mul_zero _)
  intro w hw
  have hl : w.length=q := by simpa using hw
  have hpow : (0:ℝ)^w.length=0 := zero_pow (by omega)
  have hp : S.detail i w y=0 := by simp [detail,hd,show w.length ≤ q from hl.le]
  rw [HistoryRow.variation_append,HistoryRow.variation_scale,HistoryRow.detailedRow_mass _ _ _ (by simp [hp])]
  simp [hp,HistoryRow.coarseRow,HistoryRow.variation_scale,hd,durationNN,hpow]

theorem group_zero (P : Ensemble n 1) (S : CellTables q N D) (hq : 0 < q)
    (y : GroupArguments B q D) (hd : ∀ i,(y i).1=0) :
    HistoryRow.variation (LawRow.eval (S.group P B) y)=0 := by
  rw [group,LawRow.eval_accumulate]
  apply HistoryRow.fold_variation_zero (fun m : ProgramLaw _ × LawRow P _ => m.1.eval y) (fun m => LawRow.eval m.2 y)
  · intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact correction_zero P S hq i y (hd i)
  · rfl

theorem groupSummary_zero {δ : ℝ} {P : Ensemble n 1} {T : ℝ≥0} {a b : Past 1 T}
    (lib : ChordLibrary P δ a b) (φ : Fin D → Fin lib.N → ℝ) (S : CellTables q lib.N D)
    (hq : 0 < q) (y : GroupArguments B q D) (hd : ∀ i,(y i).1=0) (sign : Bool) :
    groupSummary lib φ S B sign y=0 := by
  unfold groupSummary
  rw [HistoryRow.project_of_variation_zero _ (group_zero P S hq y hd),map_zero]

theorem program_zero (S : CellTables q N D) {P : Ensemble n 1} (i : Fin B) (y : GroupArguments B q D)
    (hd : (y i).1=0) (c : History 1) (τ : Observation 1) :
    HistoryRow.read (HistoryRow.push ((S.programLaw i).eval y) [(1,c)]) (test P τ)=test P τ c := by
  rw [HistoryRow.read_push]
  let m := (S.programLaw i).eval y
  have ht k : test P (prependObservation (m.block k) τ) c = test P τ c := by
    rw [←test_append,←jointTest_reached,←jointTest_reached]
    congr 1
    funext j
    rw [jointReached_append]
    apply Subtype.ext
    change (P.unit j).trajectory _ _ _ ((y i).1.val*(1:unitInterval).val) = _
    simp [hd,NormalizedUnit.initial]
  change (∑ k,m.weight k*HistoryRow.read [(1,c)] (test P (prependObservation (m.block k) τ))) = _
  simp only [HistoryRow.read,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,one_mul,add_zero,ht,←Finset.sum_mul,m.probability]

end CellTables
end PredictiveMemory.Cubic
