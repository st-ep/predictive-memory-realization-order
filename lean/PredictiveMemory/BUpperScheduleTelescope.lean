import PredictiveMemory.BUpperScheduleChronology
import PredictiveMemory.BUpperBankReadout

/-! Accumulation of cell and group errors along an observed window. Signed
corrections are added at the cell or group where they originate. All costs
already incurred are transported by positive probability mixtures. -/
noncomputable section
open Real
open scoped NNReal
namespace PredictiveMemory.Cubic

theorem fin_fold_charge {α : Type*} {N : ℕ} (F : α → Fin N → α) (V : ℕ → α → ℝ → Prop)
    (e c : ℝ) (r : α) (h₀ : V 0 r c)
    (hstep : ∀ (i : Fin N) s E, V i.val s E → V (i.val+1) (F s i) (E+e)) :
    V N ((List.finRange N).foldl F r) (c+(N:ℝ)*e) := by
  induction N with
  | zero => simpa using h₀
  | succ n ih =>
    rw [List.finRange_succ_last,List.foldl_append,List.foldl_map,List.foldl_cons,List.foldl_nil]
    have h := ih (fun s i => F s i.castSucc) (fun i s E hv => hstep i.castSucc s E hv)
    have last := hstep (Fin.last n) _ _ h
    rw [Nat.cast_add_one,add_mul,one_mul,←add_assoc]
    exact last

namespace HistoryRow
variable {I : Type*}

def groupFold (m : I → List CoarseMixture) (z : I → HistoryRow) (l : List I) (r : HistoryRow) :=
  l.foldl (fun s i => pushMany s (m i) ++ z i) r

theorem pull_append (l v : List CoarseMixture) (f : History 1 → ℝ) :
    pullMany (l++v) f=pullMany l (pullMany v f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append,pullMany,ih]

theorem groupFold_diff (m : I → List CoarseMixture) (z : I → HistoryRow) (l : List I)
    (r s : HistoryRow) (f : History 1 → ℝ) :
    read (groupFold m z l r) f - read (groupFold m z l s) f =
      read r (pullMany (l.flatMap m) f) - read s (pullMany (l.flatMap m) f) := by
  induction l generalizing r s with
  | nil => rfl
  | cons i l ih =>
    change read (groupFold m z l (pushMany r (m i)++z i)) f -
      read (groupFold m z l (pushMany s (m i)++z i)) f = _
    rw [ih,read_append,read_append,add_sub_add_right_eq_sub,suffix_pull,suffix_pull,
      List.flatMap_cons,pull_append]

theorem ofFn_eq_finRange_map {N : ℕ} {α : Type*} (f : Fin N → α) :
    List.ofFn f=(List.finRange N).map f := by
  apply List.ext_getElem <;> simp

theorem programList (T : CellTables q N D) (j : Fin 3) (g : Fin (2*B)) (x : BankArguments q B D) :
    (List.ofFn (T.bankProgram j g)).map (fun m => m.eval x) =
      (List.finRange B).map (fun i => (T.bankProgram j g i).eval x) := by
  rw [ofFn_eq_finRange_map,List.map_map];rfl

theorem groupFold_cell (T : CellTables q N D) (P : Ensemble n 1) (y : GroupArguments B q D) :
    LawRow.eval (T.group P B) y =
    groupFold (fun i : Fin B => [(T.programLaw i).eval y])
      (fun i => LawRow.eval (T.correction P i) y) (List.finRange B) [] := by
  rw [CellTables.group,LawRow.eval_accumulate,ofFn_eq_finRange_map,List.foldl_map]
  rfl

theorem group_variation (T : CellTables q N D) (P : Ensemble n 1) (y : GroupArguments B q D)
    {v : ℝ} (h : ∀ i : Fin B, variation (LawRow.eval (T.correction P i) y) ≤ v) :
    variation (LawRow.eval (T.group P B) y) ≤ (B:ℝ)*v := by
  rw [groupFold_cell,groupFold]
  simpa only [zero_add] using fin_fold_charge
    (fun s (i : Fin B) => pushMany s [(T.programLaw i).eval y] ++ LawRow.eval (T.correction P i) y)
    (fun _ s E => variation s ≤ E) v 0 [] (by simp [variation]) (by
      intro i s E hs
      change variation (push ((T.programLaw i).eval y) s ++ LawRow.eval (T.correction P i) y) ≤ E+v
      rw [variation_append,variation_push];exact add_le_add hs (h i))

theorem eval_bank_fold (T : CellTables q N D) (P : Ensemble n 1) (rest : History 1)
    (decode : State D → State N) (hd : LocallyLipschitz decode) (j : Fin 3) (x : BankArguments q B D) :
    LawRow.eval (T.bank P B rest decode hd j) x =
      groupFold (fun g : Fin (2*B) => (List.finRange B).map (fun i => (T.bankProgram j g i).eval x))
        (fun g => LawRow.eval (T.stored P decode hd j g) x) (List.finRange (2*B)) [(1,rest)] := by
  have h (l : List (Fin (2*B))) (r : LawRow P (BankArguments q B D)) :
      LawRow.eval (l.foldl (fun s g => LawRow.propagate s (List.ofFn (T.bankProgram j g)) ++ T.stored P decode hd j g) r) x =
       groupFold (fun g => (List.finRange B).map (fun i => (T.bankProgram j g i).eval x))
        (fun g => LawRow.eval (T.stored P decode hd j g) x) l (LawRow.eval r x) := by
    induction l generalizing r with
    | nil => rfl
    | cons g l ih =>
      rw [List.foldl_cons,ih,LawRow.eval_append,LawRow.eval_propagate,programList]
      rfl
  exact h _ _

end HistoryRow
end PredictiveMemory.Cubic
