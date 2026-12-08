import PredictiveMemory.BUpperScheduleBank

/-! Changing the window's initial history changes only the propagated
baseline. The saved signed corrections in all three banks cancel from this
comparison. Its contraction time is the exact age at observation. -/
noncomputable section
open Real Set
open scoped NNReal
namespace PredictiveMemory.Cubic
open HistoryRow
namespace CellTables
variable {q N D B : ℕ}

def timedProgram (T : CellTables q N D) (j : Fin 3) (g : Fin (2*B)) (i : Fin B) (x : BankArguments q B D) :
    TimedMixture where
  mix := (T.bankProgram j g i).eval x
  duration := durationNN (x.1 (Schedule.Grid.cell g i))
  common_duration := by
    intro a
    apply NNReal.eq
    change (x.1 (Schedule.Grid.cell g i)).val*(1:unitInterval).val=_
    simp [durationNN]

def timedWindow (T : CellTables q N D) (j : Fin 3) (x : BankArguments q B D) : List TimedMixture :=
  (List.finRange (2*B)).flatMap (fun g => (List.finRange B).map (fun i => T.timedProgram j g i x))

theorem timedWindow_mix (T : CellTables q N D) (j : Fin 3) (x : BankArguments q B D) :
    (T.timedWindow j x).map TimedMixture.mix =
      (List.finRange (2*B)).flatMap (fun g => (List.finRange B).map (fun i => (T.bankProgram j g i).eval x)) := by
  rw [timedWindow,List.map_flatMap]; simp only [List.map_map];rfl

theorem timedWindow_age (T : CellTables q N D) (G : Schedule.Grid B) (j : Fin 3) (k : ℕ) (t : ℝ≥0)
    (ht : (t:ℝ) ∈ Icc (G.start j k) (G.start j k+2*G.H)) (x : BankArguments q B D)
    (h : ∀ i, x.1 i=G.duration j i t) :
    ((T.timedWindow j x).map (fun v => (v.duration:ℝ))).sum=(t:ℝ)-G.start j k := by
  rw [timedWindow,List.map_flatMap,List.flatMap_def,List.sum_flatten,List.map_map]
  simp only [List.map_map,Function.comp_def,timedProgram,durationNN,h]
  simp_rw [←ofFn_eq_finRange_map,List.sum_ofFn]
  exact G.group_duration_total j k t ht

theorem bank_initial_diff (T : CellTables q N D) (P : Ensemble n 1) (decode : State D → State N)
    (hd : LocallyLipschitz decode) (j : Fin 3) (x : BankArguments q B D) (c s : History 1) (τ : Observation 1) :
    T.bankValue P B c decode hd j τ x-T.bankValue P B s decode hd j τ x =
      pullMany ((T.timedWindow j x).map TimedMixture.mix) (test P τ) c -
      pullMany ((T.timedWindow j x).map TimedMixture.mix) (test P τ) s := by
  unfold bankValue
  rw [eval_bank_fold,eval_bank_fold,groupFold_diff,timedWindow_mix]
  simp only [HistoryRow.read,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,one_mul,add_zero]

end CellTables
namespace Schedule.Grid
variable {B : ℕ} (G : Grid B)

theorem restart (T : CellTables q N D) (P : Ensemble n 1) (decode : State D → State N)
    (hd : LocallyLipschitz decode) (j : Fin 3) (k : ℕ) (t : ℝ≥0)
    (ht : (t:ℝ) ∈ Icc (G.start j k) (G.start j k+2*G.H))
    (hage : G.start j k=0 ∨ G.H/2 ≤ (t:ℝ)-G.start j k)
    (x : BankArguments q B D) (h : ∀ i, x.1 i=G.duration j i t) (u : Input 1)
    (rest : History 1) (hrest : ∀ i, (jointReached P rest i).val=0) (τ : Observation 1) :
    |T.bankValue P B (currentHistory u (G.cut j k t 0)) decode hd j τ x - T.bankValue P B rest decode hd j τ x| ≤
      160*sqrt n*exp (-G.H/4) := by
  let c := currentHistory u (G.cut j k t 0)
  let l := T.timedWindow j x
  change |T.bankValue P B c decode hd j τ x-T.bankValue P B rest decode hd j τ x| ≤ _
  rw [T.bank_initial_diff]
  rcases hage with zero|age
  · have time : G.cut j k t 0=0 := NNReal.eq ((G.cut_zero j k t ht.1).trans zero)
    have e (i) : (jointReached P c i).val=0 := by
      dsimp only [c];rw [time];exact (P.unit i).initial ..
    have hs := suffix_fading P c rest l (η:=0) (fun i => by rw [e i,hrest i]; simp [euclideanDist]) τ
    simp only [mul_zero,zero_mul] at hs
    exact hs.trans (by positivity)
  · have hs := reset_baseline P c rest hrest l τ
    rw [suffix_pull,suffix_pull] at hs
    simp only [HistoryRow.read,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,one_mul,add_zero] at hs
    have hh := T.timedWindow_age G j k t ht x h
    change ((l.map fun v => (v.duration:ℝ)).sum) = _ at hh
    exact hs.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hh,age])) (by positivity))

end Schedule.Grid
end PredictiveMemory.Cubic
