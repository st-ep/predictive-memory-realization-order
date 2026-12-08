import PredictiveMemory.BExperimentBankObserved

/-! Each prefix of the two polynomial-bin histories ends at physical rest.
Both histories use the same subsequent read, even after opposite writes. -/
noncomputable section
open Real Set MeasureTheory
open scoped NNReal
namespace PredictiveMemory.CubicExperiment.Calendar
open PreparedPath Replay ScoreDesign
variable {k S : ℕ}

def resting (ss : List Segment) :=
  position (programInput ss) (duration ss)=0 ∧ velocity (programInput ss) (duration ss)=0

theorem resting_nil : resting [] := by simp [resting,position,velocity,firstAddress,secondAddress]

theorem LaneSettings.append_rest {D : ScoreDesign k S} {T lo root lane : ℝ} (s : LaneSettings D T lo root lane)
    {J : ℕ} {P : ℝ} (hP : 4 < P) (v : Fin (J*S) → ℝ) (hv : ∀ i, |v i| ≤ 1)
    (L : ℝ≥0) (hL : J*P ≤ L) (ss : List Segment) (hs : resting ss) :
    resting (ss++[(arrayPath D J P T lane v).segment L]) := by
  let A := arrayPath D J P T lane v
  have h₀ := s.initial hP v
  have h := A.executed L ss [] hs.1 hs.2 h₀.1 h₀.2 (fun t _ => s.array_bound hP v hv t) (right_mem_Icc.2 L.2)
  simp only [List.append_nil] at h
  unfold resting
  change position _ (duration (ss++[A.segment L]))=0 ∧ velocity _ (duration (ss++[A.segment L]))=0
  have hd : (duration (ss++[A.segment L]):ℝ)=(duration ss:ℝ)+L := by simp [A,PreparedPath.segment]
  rw [hd,h.1,h.2,show A.displacement L=0 from s.parked hP v hL .pos,show A.speed L=0 from s.parked hP v hL .speed]
  exact ⟨rfl,by ring⟩

theorem sign_bound (x : ℝ) : |sign x| ≤ 1 := by rcases sign_apply_eq x with h|h|h <;> rw [h] <;> norm_num

theorem after_write {D : ScoreDesign k S} {T lo root : ℝ} (sw : LaneSettings D T lo root (4/100))
    {J : ℕ} {P H : ℝ≥0} (hP : 4 < (P:ℝ)) (hH : J*(P:ℝ) ≤ H)
    (ss : List Segment) (hs : resting ss) (p : WriteSphere (J*S/4)) :
    resting (ss++(designBank D J P H T).writes p) := by
  rw [design_write]
  exact sw.append_rest hP _ (abs_entry_le p) _ hH _ hs

theorem after_read {D : ScoreDesign k S} {T lo root : ℝ} (sr : LaneSettings D T lo root (5/100))
    {J : ℕ} {P H : ℝ≥0} (hP : 4 < (P:ℝ)) (ss : List Segment) (hs : resting ss) (p : WriteSphere (J*S/4)) :
    resting (ss++(designBank D J P H T).reads p) := by
  rw [design_read]
  apply sr.append_rest hP _ (fun _ => sign_bound _) _ _ _ hs
  push_cast
  exact le_add_of_nonneg_right (by positivity)

theorem history_rest {D : ScoreDesign k S} {T lo root : ℝ} (sw : LaneSettings D T lo root (4/100))
    (sr : LaneSettings D T lo root (5/100)) {J : ℕ} {P H : ℝ≥0} (hP : 4 < (P:ℝ)) (hH : J*(P:ℝ) ≤ H)
    (side : Bool) (ps : List (WriteSphere (J*S/4))) : resting ((designBank D J P H T).history side ps) := by
  induction ps with
  | nil => exact resting_nil
  | cons p ps ih => exact after_read sr hP _ (after_write sw hP hH _ ih _) p

/-- The mark on the terminal clock window is the *actual* entry furnished
by the input. The equality is necessarily a.e. in the time coordinate. -/
theorem LaneSettings.observed_terminal {D : ScoreDesign k S} {T lo root lane : ℝ} (s : LaneSettings D T lo root lane)
    {J : ℕ} {P : ℝ} (hP : 4 < P) (v : Fin (J*S) → ℝ) (hv : ∀ i, |v i| ≤ 1)
    (L : ℝ≥0) (hL : J*P ≤ L) (ss vv : List Segment) (hs : resting ss)
    (i : Fin J) (l : Fin S) :
    let u := programInput ((ss++[(arrayPath D J P T lane v).segment L])++vv)
    let start := (duration ss:ℝ)+i.val*P
    let last := Fin.last (2*k)
    ∀ᵐ q, q ∈ Icc (D.clockLo l start lane last) (D.clockHi l start lane last) →
      terminalMark u q=v (finProdFinEquiv (i,l))/10 := by
  let start := (duration ss:ℝ)+i.val*P
  let last := Fin.last (2*k)
  filter_upwards [s.executed_acc hP v hv L ss vv hs.1 hs.2 i] with q hq ht
  have h := s.core_sample l (fun l => v (finProdFinEquiv (i,l))) (fun _ => hv _) (D.clock_core_position l start s.lane_pos (i:=last) (t:=q) ht)
  have eq : q-(duration ss:ℝ)-i.val*P=q-start := by dsimp [start]; ring
  have ht' := h.1
  change q-((duration ss:ℝ)+i.val*P) ∈ Icc (0:ℝ) 4 at ht'
  have hn : (i.val:ℝ)+1 ≤ J := by exact_mod_cast i.isLt
  have hw : q ∈ Icc (duration ss:ℝ) ((duration ss:ℝ)+L) := by
    have hP₀ : 0 ≤ P := by linarith
    constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg i.val) hP₀,mul_le_mul_of_nonneg_right hn hP₀,ht'.1,ht'.2]
  rw [hq hw (eq.symm ▸ ht'),eq]
  exact h.2.2.2.2.2 rfl

end PredictiveMemory.CubicExperiment.Calendar
