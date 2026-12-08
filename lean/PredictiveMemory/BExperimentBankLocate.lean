import PredictiveMemory.BExperimentBankOuterScale
import PredictiveMemory.BExperimentBankHistories

/-! Identification of the active four-unit cycle from a single actual root
observation. If the span is at most one, all other labels then lie in that
same cycle, including arbitrary permutations of internal event times. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped NNReal
namespace PredictiveMemory.CubicExperiment.Calendar
open PreparedPath Replay
variable {k S : ℕ}

theorem LaneSettings.segment_states {D : ScoreDesign k S} {T lo root lane : ℝ} (s : LaneSettings D T lo root lane)
    {J : ℕ} {P : ℝ} (hP : 4 < P) (v : Fin (J*S) → ℝ) (hv : ∀ i, |v i| ≤ 1)
    (L : ℝ≥0) (ss vv : List Segment) (hs : resting ss) {q : ℝ} (hq : q ∈ Icc (duration ss:ℝ) ((duration ss:ℝ)+L)) :
    let A := arrayPath D J P T lane v
    let u := programInput ((ss++[A.segment L])++vv)
    position u q=A.displacement (q-duration ss) ∧ velocity u q=A.speed (q-duration ss)/2 := by
  have h₀ := s.initial hP v
  have ht : q-(duration ss:ℝ) ∈ Icc (0:ℝ) L := ⟨sub_nonneg.mpr hq.1,by linarith [hq.2]⟩
  simpa only [add_sub_cancel] using (arrayPath D J P T lane v).executed L ss vv hs.1 hs.2 h₀.1 h₀.2
    (fun z _ => s.array_bound hP v hv z) ht

theorem OuterSettings.locate_root {D : ScoreDesign k S} {T lo root lane : ℝ} (s : OuterSettings D T lo root lane)
    {J : ℕ} {P : ℝ} (hP : 4 < P) (v : Fin (J*S) → ℝ) (hv : ∀ i, |v i| ≤ 1)
    (L : ℝ≥0) (ss vv : List Segment) (hs : resting ss) {q : ℝ} (hq : q ∈ Icc (duration ss:ℝ) ((duration ss:ℝ)+L))
    (hx : position (programInput ((ss++[(arrayPath D J P T lane v).segment L])++vv)) q ∈ Icc lo (lo+root))
    (hvel : 0 < velocity (programInput ((ss++[(arrayPath D J P T lane v).segment L])++vv)) q) :
    ∃ i : Fin J, q-((duration ss:ℝ)+i.val*P) ∈ Icc (4/3:ℝ) (7/3) ∧
      |velocity (programInput ((ss++[(arrayPath D J P T lane v).segment L])++vv)) q-lane| ≤ 1/2000 := by
  let A := arrayPath D J P T lane v
  have state := s.toLaneSettings.segment_states hP v hv L ss vv hs hq
  rw [state.1] at hx
  rw [state.2] at hvel ⊢
  have moving : ∃ i : Fin J, (q-(duration ss:ℝ))-i.val*P ∈ Icc (0:ℝ) 4 := by
    by_contra! hn
    have hzero : A.speed (q-duration ss)=0 := arrayPath_quiet s.geometry s.margin s.lane_pos
      (s.root_inside.trans Ioo_subset_Icc_self) v hn .speed
    change 0 < A.speed (q-duration ss)/2 at hvel
    rw [hzero] at hvel; linarith
  obtain ⟨i,hi⟩ := moving
  have hp := arrayPath_on s.geometry s.margin s.lane_pos (s.root_inside.trans Ioo_subset_Icc_self) hP v i hi
  let B := localPass D T lane (fun l => v (finProdFinEquiv (i,l)))
  let y := (q-duration ss)-i.val*P
  have e₁ : A.displacement (q-duration ss)=B.displacement y := hp .pos
  have e₂ : A.speed (q-duration ss)=B.speed y := hp .speed
  change A.displacement (q-duration ss) ∈ _ at hx
  change 0 < A.speed (q-duration ss)/2 at hvel
  rw [e₁] at hx; rw [e₂] at hvel
  have h := s.positive_visit _ (fun l => hv _) hx (by linarith)
  refine ⟨i,?_,?_⟩
  · rw [show q-((duration ss:ℝ)+i.val*P)=y by dsimp [y]; ring]; exact h.1
  · change |A.speed (q-duration ss)/2-lane| ≤ _; rw [e₂]; exact h.2

/-- A surviving root located above fixes the unique cycle for every other
label in an arm admitting arbitrary internal time permutations. -/
theorem short_arm_inside {k : ℕ} (x : ScoreDesign.ArmTimes k) (start : ℝ)
    (hr : ScoreDesign.atLabel x 0-start ∈ Icc (4/3:ℝ) (7/3))
    (hend : ScoreDesign.atLabel x (2*k)-ScoreDesign.atLabel x 0 ≤ 1)
    (hd : ∀ q, x q ∈ Icc (ScoreDesign.atLabel x 0) (ScoreDesign.atLabel x (2*k))) :
    ∀ q, x q-start ∈ Icc (0:ℝ) 4 := by
  intro q; exact ⟨by linarith [hr.1,(hd q).1],by linarith [hr.2,(hd q).2]⟩

theorem slot_unique {J : ℕ} {P start t : ℝ} (hP : 4 < P) {i j : Fin J}
    (hi : t-(start+i.val*P) ∈ Icc (0:ℝ) 4) (hj : t-(start+j.val*P) ∈ Icc (0:ℝ) 4) : i=j := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · have e : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right e (show 0 ≤ P by linarith),hi.2,hj.1]
  · have e : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right e (show 0 ≤ P by linarith),hj.2,hi.1]

end PredictiveMemory.CubicExperiment.Calendar
