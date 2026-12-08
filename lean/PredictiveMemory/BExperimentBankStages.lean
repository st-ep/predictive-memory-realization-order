import PredictiveMemory.BExperimentBankHistories

/-! Index the actual histories in chronological order. Prefix duration and
terminal observation time are independent of the selected antipodal writes. -/
noncomputable section
open Real Set
open scoped NNReal
namespace PredictiveMemory.CubicExperiment.Calendar
open Replay
variable {d : ℕ}

def stage (B : Bank d) (side : Bool) (p : WriteSphere d) :=
  B.writes (if side then p else -p)++B.reads p

theorem history_eq_stages (B : Bank d) (side : Bool) (ps : List (WriteSphere d)) :
    B.history side ps=ps.reverse.flatMap (stage B side) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [Bank.history,ih,List.flatMap_append,stage,List.append_assoc]

def earlier (B : Bank d) (side : Bool) (ps : List (WriteSphere d)) (b : ℕ) :=
  (ps.reverse.take b).flatMap (stage B side)

def later (B : Bank d) (side : Bool) (ps : List (WriteSphere d)) (b : ℕ) :=
  (ps.reverse.drop (b+1)).flatMap (stage B side)

def chosen (ps : List (WriteSphere d)) (b : Fin ps.length) : WriteSphere d :=
  ps.reverse[b.val]'(by simp)

theorem earlier_history (B : Bank d) (side : Bool) (ps : List (WriteSphere d)) (b : ℕ) :
    earlier B side ps b=B.history side (ps.reverse.take b).reverse := by simp [earlier,history_eq_stages]

theorem earlier_duration (B : Bank d) (side : Bool) (ps : List (WriteSphere d)) (b : Fin ps.length) :
    duration (earlier B side ps b) = b.val*(B.writeTime+B.readTime) := by
  rw [earlier_history,Bank.duration_history]
  simp

/-- The algebraic history split is an equality of lists of bona fide program
segments, so it is respected by the model input and its physical outputs. -/
theorem history_at_stage (B : Bank d) (side : Bool) (ps : List (WriteSphere d)) (b : Fin ps.length) :
    B.history side ps=(((earlier B side ps b++B.writes (if side then chosen ps b else -chosen ps b))++
      B.reads (chosen ps b))++later B side ps b) := by
  rw [history_eq_stages]
  have eqn : ps.reverse=ps.reverse.take b.val++chosen ps b::ps.reverse.drop (b.val+1) := by
    rw [show chosen ps b::ps.reverse.drop (b.val+1)=ps.reverse.drop b.val from List.getElem_cons_drop (by simp)]; exact (List.take_append_drop _ _).symm
  conv_lhs => rw [eqn]
  simp [earlier,later,List.flatMap_append,stage,List.append_assoc]

theorem earlier_rest {k S : ℕ} {D : ScoreDesign k S} {T lo root : ℝ} (sw : LaneSettings D T lo root (4/100))
    (sr : LaneSettings D T lo root (5/100)) {J : ℕ} {P H : ℝ≥0} (hP : 4 < (P:ℝ)) (hH : J*(P:ℝ) ≤ H)
    (side : Bool) (ps : List (WriteSphere (J*S/4))) (b : ℕ) :
    resting (earlier (designBank D J P H T) side ps b) := by
  rw [earlier_history]; exact history_rest sw sr hP hH _ _

end PredictiveMemory.CubicExperiment.Calendar
