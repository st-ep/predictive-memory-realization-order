import PredictiveMemory.LowerPulseSlots
import PredictiveMemory.Histories
import PredictiveMemory.AdaptiveGram

/-! Common switching times for the adaptive writer. Programs are chronological,
while the list of completed rounds has the most recent entry first. -/

noncomputable section
open Set Metric Matrix Filter
open scoped NNReal
namespace PredictiveMemory.LowerPulse

abbrev SignedProgram := List (Bool × ℝ≥0)
abbrev WritingSchedule := List SignedProgram

structure WriteCell (j : ℕ) where
  duration : ℝ≥0
  source : Bool ⊕ Fin j

def signedAmplitude (sign : Bool) : ℝ := if sign then 1/8 else -(1/8)

def fixedCells {j : ℕ} (p : SignedProgram) : List (WriteCell j) :=
  p.map fun (s,t) => ⟨t,Sum.inl s⟩

def programDuration (p : SignedProgram) : ℝ≥0 := (p.map Prod.snd).sum

def older {j : ℕ} (c : WriteCell j) : WriteCell (j+1) :=
  ⟨c.duration,c.source.map id Fin.succ⟩

def writeCells (ell : ℝ≥0) : (s : WritingSchedule) → List (WriteCell s.length)
  | [] => []
  | p::s => (writeCells ell s).map older ++ fixedCells p ++ [⟨ell,Sum.inr 0⟩]

def scheduleDuration (ell : ℝ≥0) : WritingSchedule → ℝ≥0
  | [] => 0
  | p::s => scheduleDuration ell s + programDuration p + ell

theorem cells_duration (ell : ℝ≥0) (s : WritingSchedule) :
    ((writeCells ell s).map WriteCell.duration).sum = scheduleDuration ell s := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    simp [writeCells,scheduleDuration,fixedCells,programDuration,List.map_map,Function.comp_def,older] at ih ⊢
    rw [ih]
    exact (add_assoc _ _ _).symm

def cellSegment {j : ℕ} {ρ : ℝ} (hρ : ρ≤1) (a : Amplitudes j ρ) (c : WriteCell j) :
    Replay.Segment where
  duration := c.duration
  value _ := c.source.elim signedAmplitude (fun i => a.val i)
  measurable_value := measurable_const
  bounded_value _ := by
    rcases c with ⟨t,sign|i⟩
    · cases sign <;> norm_num [signedAmplitude]
    · exact (slotControl hρ a i).property 0

def scheduleSegments {ρ : ℝ} (hρ : ρ≤1) (ell : ℝ≥0) (s : WritingSchedule) (a : Amplitudes s.length ρ) :=
  (writeCells ell s).map (cellSegment hρ a)

theorem schedule_duration {ρ : ℝ} (hρ : ρ≤1) (ell : ℝ≥0) (s : WritingSchedule) (a : Amplitudes s.length ρ) :
    Replay.duration (scheduleSegments hρ ell s a) = scheduleDuration ell s := by
  simpa [Replay.duration,scheduleSegments,List.map_map,Function.comp_def,cellSegment] using cells_duration ell s

def schedulePast {ρ : ℝ} (hρ : ρ≤1) (ell : ℝ≥0) (s : WritingSchedule) (a : Amplitudes s.length ρ) :
    Past 1 (scheduleDuration ell s) :=
  pastOf _ (Replay.programRaw (scheduleSegments hρ ell s a))

theorem cells_signal_dist {j : ℕ} {ρ : ℝ} (hρ : ρ≤1) (a b : Amplitudes j ρ)
    (cs : List (WriteCell j)) (t : ℝ) :
    |Replay.signal (cs.map (cellSegment hρ a)) t - Replay.signal (cs.map (cellSegment hρ b)) t| ≤ dist a b := by
  induction cs generalizing t with
  | nil => simp [Replay.signal]
  | cons c cs ih =>
    simp only [List.map_cons,Replay.signal]
    by_cases ht : t<c.duration
    · simp only [cellSegment,ht,if_true]
      cases c.source with
      | inl sign => simp
      | inr i => exact PiLp.dist_apply_le a.val b.val i
    · simpa [cellSegment,ht] using ih (t-c.duration)

theorem schedulePast_dist {ρ : ℝ} (hρ : ρ≤1) (ell : ℝ≥0) (s : WritingSchedule) (a b : Amplitudes s.length ρ) :
    pastDist (schedulePast hρ ell s a) (schedulePast hρ ell s b) ≤ scheduleDuration ell s * dist a b := by
  apply pastDist_le_of_bound
  intro t _
  apply (pi_norm_le_iff_of_nonneg dist_nonneg).mpr
  intro _
  exact cells_signal_dist hρ a b (writeCells ell s) t

/-- Each pulling-back average is measured on the actual preceding schedule. -/
def frameRows {M : ℕ} (w : WritingSchedule → SignedProgram → State M) :
    WritingSchedule → List (State M)
  | [] => []
  | p::s => w s p :: frameRows w s

theorem frameRows_length {M : ℕ} (w : WritingSchedule → SignedProgram → State M) (s : WritingSchedule) :
    (frameRows w s).length = s.length := by
  induction s with
  | nil => rfl
  | cons p s ih => simp [frameRows,ih]

/-- A finite adaptive run of short tests and real reserved intervals, with
their chronological cut and reverse-indexed Gram vectors tied together. -/
theorem fixed_writing_schedule {M : ℕ} {level B : ℝ} (hl : 0<level) (hM : 0<M) (hB : 0≤B)
    (ell gainTime : ℝ≥0) (w : WritingSchedule → SignedProgram → State M)
    (probe : ∀ s : WritingSchedule, s.length<testBudget M level B →
      scheduleDuration ell s ≤ s.length*(gainTime+ell) →
      ∀ a : State M, a ⬝ᵥ a=1 → ∃ p : SignedProgram, programDuration p ≤ gainTime ∧
        w s p ⬝ᵥ w s p ≤ B ∧ 4*level ≤ (a ⬝ᵥ w s p)^2) :
    ∃ s : WritingSchedule, s.length ≤ testBudget M level B ∧
      scheduleDuration ell s ≤ s.length*(gainTime+ell) ∧
      ∀ a : State M, a ⬝ᵥ a=1 → level ≤ writingEnergy a (frameRows w s) := by
  let hist := fun ws : List (State M) => ∃ s : WritingSchedule, frameRows w s = ws ∧
    scheduleDuration ell s ≤ s.length*(gainTime+ell)
  have init : hist [] := ⟨[],rfl,by simp [scheduleDuration]⟩
  have ext : ∀ ws, hist ws → ws.length < testBudget M level B → ∀ a : State M, a ⬝ᵥ a = 1 →
      ∃ r, hist (r::ws) ∧ r ⬝ᵥ r ≤ B ∧ 4*level ≤ (a ⬝ᵥ r)^2 := by
    rintro _ ⟨s,rfl,ht⟩ hlen a ha
    rw [frameRows_length] at hlen
    obtain ⟨p,hp,hb,hgain⟩ := probe s hlen ht a ha
    refine ⟨w s p,⟨p::s,rfl,?_⟩,hb,hgain⟩
    simp only [scheduleDuration,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (add_le_add (add_le_add ht hp) (le_refl ell)).trans_eq (by ac_rfl)
  obtain ⟨_,⟨s,rfl,ht⟩,hlen,he⟩ := adaptive_writing_schedule hl hist init ext (testBudget_forces_stop hM hl hB)
  exact ⟨s, (frameRows_length w s) ▸ hlen,ht,he⟩

end PredictiveMemory.LowerPulse
