import PredictiveMemory.BExperimentBankOff

/-! Sum the disjoint diagonal gains and charge every remaining contribution
to the true score integral on the two histories. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped NNReal BigOperators
namespace PredictiveMemory.CubicExperiment.Calendar.Schedule
open Replay ScoreDesign
variable {k S J : ℕ} {D : ScoreDesign k S}

private theorem reindex {R J S : ℕ} (F : Fin R → Fin J → Fin S → ℝ) :
    (∑ l, ∑ p : Fin R × Fin J, F p.1 p.2 l) =
      ∑ b, ∑ z : Fin (J*S), F b (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2 := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm, ← Fintype.sum_prod_type (fun p : Fin J × Fin S => F b p.1 p.2)]
  exact (Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin J × Fin S => F b p.1 p.2)).symm

def offCost (R J : ℕ) (P H M : ℝ) := ((1281:ℝ)^4*(4000*M)^2)*((R*J:ℕ)*(64/P^4)+((R*J:ℕ):ℝ)^2/H^4)

theorem score_lower_from_diagonal (g : Schedule D J) (ps : List (WriteSphere (J*S/4))) (hR : 0 < ps.length)
    (hP : 8 ≤ (g.P:ℝ)) (hH : 0 < (g.H:ℝ)) {δ M : ℝ} (hk : TailKernels D g.margin δ)
    (geom : ∀ l, TreeGeometry D l g.margin) (hm : OffBudget D g.H M) (hZ : ∀ z, 0 ≤ z → |D.smoothing z| ≤ 1) :
    let t : ℝ≥0 := ps.length*(3*g.H+J*g.P)
    (∑ b, ∑ z, (diagonalMass D J g.P g.H g.B ps t true b z-diagonalMass D J g.P g.H g.B ps t false b z)) -
      2*S*(offCost ps.length J g.P g.H M+((t:ℝ)^(2*k+1))^2*rawTail k δ) ≤
      D.score (g.input ps true) t - D.score (g.input ps false) t := by
  classical
  let t : ℝ≥0 := ps.length*(3*g.H+J*g.P)
  let E := offCost ps.length J g.P g.H M+((t:ℝ)^(2*k+1))^2*rawTail k δ
  let F := fun (side : Bool) (b : Fin ps.length) (j : Fin J) (l : Fin S) =>
    ∫ x in g.diagonalBox l b j, D.integrand (g.input ps side) l t x
  let A := fun (side : Bool) (l : Fin S) => ∫ x in domain k t, D.integrand (g.input ps side) l t x
  have point (l : Fin S) : (∑ p : Fin ps.length × Fin J, (F true p.1 p.2 l-F false p.1 p.2 l))-2*E ≤ A true l-A false l := by
    have hp := g.leaf_partition ps hR hH true l hk (geom l)
    have hn := g.leaf_partition ps hR hH false l hk (geom l)
    have hp' := g.off_total (R:=ps.length) hP hH (g.input ps true) l t hm hZ
    have hn' := g.off_total (R:=ps.length) hP hH (g.input ps false) l t hm hZ
    simp only [Bool.false_eq_true,if_false,if_true,signed,integral_neg,Finset.sum_neg_distrib] at hp hn
    rw [Finset.sum_sub_distrib]
    dsimp only [F,A,E,offCost,t] at *
    linarith
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun l _ => point l)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [reindex (F true),reindex (F false)] at h
  have idF (side : Bool) (b : Fin ps.length) (z : Fin (J*S)) :
      F side b (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2 = diagonalMass D J g.P g.H g.B ps t side b z := by
    simp [F,diagonalBox,start,diagonalMass,input]
  simp only [idF] at h
  change _ ≤ (∑ l, A true l) - ∑ l, A false l
  apply le_trans _ h
  simp only [Finset.sum_sub_distrib]
  dsimp only [E,t]
  exact le_of_eq (by ring)

end PredictiveMemory.CubicExperiment.Calendar.Schedule
