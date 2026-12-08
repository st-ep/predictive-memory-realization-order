import PredictiveMemory.BUpperScheduleTelescope

/-! Error of the actual three-bank readout from its cell snapshots. A completed
group may have recycled every detail register by the observation time. Its
saved signed summary is compared with the snapshot at the end of that group. -/
noncomputable section
open Set Real
open scoped NNReal
namespace PredictiveMemory.Cubic.HistoryRow

private theorem flat_single {I J : Type*} (l : List I) (f : I → J) :
    l.flatMap (fun i => [f i])=l.map f := by induction l <;> simp [*]

theorem cell_chain (P : Ensemble n 1) (N : ℕ) (c : ℕ → History 1)
    (m : Fin N → CoarseMixture) (z : Fin N → HistoryRow) {e E : ℝ}
    (r : HistoryRow) (h₀ : ∀ τ, |test P τ (c 0)-read r (test P τ)| ≤ E)
    (hcell : ∀ (i : Fin N) τ, |test P τ (c (i.val+1)) -
      (read (push (m i) [(1,c i.val)]) (test P τ)+read (z i) (test P τ))| ≤ e)
    (τ : Observation 1) :
    |test P τ (c N) - (read (pushMany r ((List.finRange N).map m)) (test P τ) +
      read (groupFold (fun i => [m i]) z (List.finRange N) []) (test P τ))| ≤ E+(N:ℝ)*e := by
  let F := fun s (i : Fin N) => pushMany s [m i]++z i
  have run := fin_fold_charge F (fun i s E => ∀ τ, |test P τ (c i) - read s (test P τ)| ≤ E)
    e E r h₀ (by
      intro i s v close ξ
      have ht := push_distance P [(1,c i.val)] s (m i) (fun η => by simpa [read] using close η) ξ
      change |test P ξ (c (i.val+1))-read (push (m i) s++z i) (test P ξ)| ≤ v+e
      rw [read_append]
      apply (abs_sub_le _ (read (push (m i) [(1,c i.val)]) (test P ξ)+read (z i) (test P ξ)) _).trans
      rw [add_sub_add_right_eq_sub]
      linarith only [ht,hcell i ξ])
  have v := run τ
  change |test P τ (c N) - read (groupFold (fun i => [m i]) z (List.finRange N) r) (test P τ)| ≤ _ at v
  have d := groupFold_diff (fun i => [m i]) z (List.finRange N) r [] (test P τ)
  rw [flat_single,←suffix_pull] at d
  have zero : read [] (pullMany ((List.finRange N).map m) (test P τ))=0 := rfl
  rw [zero,sub_zero] at d
  rwa [show read (groupFold (fun i => [m i]) z (List.finRange N) r) (test P τ) = _
    from (sub_eq_iff_eq_add.mp d)] at v

end PredictiveMemory.Cubic.HistoryRow

namespace PredictiveMemory.Cubic.Schedule.Grid
open HistoryRow
variable {B : ℕ} (G : Grid B)

theorem bank_from_true (T : CellTables q N D) (P : Ensemble n 1)
    (decode : State D → State N) (hd : LocallyLipschitz decode)
    (j : Fin 3) (k : ℕ) (t : ℝ≥0) (ht : (t:ℝ) ∈ Icc (G.start j k) (G.start j k+2*G.H))
    (u : Input 1) (x : BankArguments q B D) (y : Fin (2*B) → GroupArguments B q D)
    (hm : ∀ g i, (T.programLaw i).eval (y g)=(T.bankProgram j g i).eval x)
    {cellCost storeCost : ℝ}
    (hcell : ∀ g i τ, let a := G.cut j k t (cell g i).val
      |test P τ (appendBlock (currentHistory u a) (G.actualBlock j k t u (cell g i))) -
       (read (push ((T.programLaw i).eval (y g)) [(1,currentHistory u a)]) (test P τ)+
        read (LawRow.eval (T.correction P i) (y g)) (test P τ))| ≤ cellCost)
    (hst : ∀ g τ, |read (LawRow.eval (T.group P B) (y g)) (test P τ) -
       read (LawRow.eval (T.stored P decode hd j g) x) (test P τ)| ≤ storeCost)
    (τ : Observation 1) :
    |test P τ (currentHistory u t)-T.bankValue P B (currentHistory u (G.cut j k t 0)) decode hd j τ x| ≤
      (2*(B:ℝ))*((B:ℝ)*cellCost+storeCost) := by
  let C := fun p : ℕ => currentHistory u (G.cut j k t (p*B))
  let mix := fun g : Fin (2*B) => (List.finRange B).map (fun i => (T.bankProgram j g i).eval x)
  let z := fun g : Fin (2*B) => LawRow.eval (T.stored P decode hd j g) x
  let r : HistoryRow := [(1,currentHistory u (G.cut j k t 0))]
  have init : ∀ ξ, |test P ξ (C 0)-read r (test P ξ)| ≤ 0 := by simp [C,r,HistoryRow.read]
  have h := fin_fold_charge (fun s g => pushMany s (mix g)++z g)
    (fun p s E => ∀ ξ, |test P ξ (C p)-read s (test P ξ)| ≤ E) ((B:ℝ)*cellCost+storeCost) 0 r init (by
      intro g s v close ξ
      let c := fun i : ℕ => currentHistory u (G.cut j k t (g.val*B+i))
      let m := fun i : Fin B => (T.programLaw i).eval (y g)
      let corr := fun i : Fin B => LawRow.eval (T.correction P i) (y g)
      have hstart (η) : |test P η (c 0)-read s (test P η)| ≤ v := by simpa [c,C] using close η
      have cellErr (i : Fin B) (η) : |test P η (c (i.val+1)) -
          (read (push (m i) [(1,c i.val)]) (test P η)+read (corr i) (test P η))| ≤ cellCost := by
        have e := hcell g i η
        dsimp only at e
        rw [G.cut_advance j k t ht u (cell g i)] at e
        simpa only [cell,c,m,corr,Nat.add_assoc] using e
      have ce := cell_chain P B c m corr s hstart cellErr ξ
      have ee : c B=C (g.val+1) := by dsimp [c,C];rw [Nat.add_mul,Nat.one_mul]
      have me : (List.finRange B).map m=mix g := by dsimp [m,mix]; simp only [hm]
      rw [ee,me,←groupFold_cell] at ce
      rw [read_append]
      apply (abs_sub_le _ (read (pushMany s (mix g)) (test P ξ)+read (LawRow.eval (T.group P B) (y g)) (test P ξ)) _).trans
      rw [add_sub_add_left_eq_sub]
      linarith only [ce,hst g ξ])
  have endEq : C (2*B)=currentHistory u t := by dsimp [C];rw [show 2*B*B=2*B^2 by ring,G.cut_last j k t ht.2]
  have obs := h τ
  rw [endEq] at obs
  unfold CellTables.bankValue
  rw [eval_bank_fold]
  simpa only [groupFold,mix,z,r,Nat.cast_mul,Nat.cast_ofNat,zero_add] using obs

end PredictiveMemory.Cubic.Schedule.Grid
