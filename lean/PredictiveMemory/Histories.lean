import PredictiveMemory.Model
import PredictiveMemory.Writes
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
open Set MeasureTheory
open scoped NNReal Topology

namespace PredictiveMemory.Replay

/-- A bounded measurable scalar control segment. The values used during
its execution are those at local times `[0,duration)`. -/
structure Segment where
  duration : ℝ≥0
  value : ℝ → ℝ
  measurable_value : Measurable value
  bounded_value : ∀ t, |value t| ≤ 1

def duration (s : List Segment) := (s.map Segment.duration).sum

def signal : List Segment → ℝ → ℝ
  | [], _ => 0
  | s :: tail, t => if t < s.duration then s.value t else signal tail (t-s.duration)

theorem measurable_signal (s : List Segment) : Measurable (signal s) := by
  induction s with
  | nil => exact measurable_const
  | cons s tail ih =>
    exact s.measurable_value.ite measurableSet_Iio (ih.comp (measurable_id.sub measurable_const))

theorem bounded_signal (s : List Segment) (t : ℝ) : |signal s t| ≤ 1 := by
  induction s generalizing t with
  | nil => simp [signal]
  | cons s tail ih =>
    simp only [signal]
    split_ifs
    · exact s.bounded_value _
    · exact ih _

/-- The model's common scalar measurable input, modulo a.e. equality. -/
def programRaw (s : List Segment) : RawInput 1 :=
  ⟨fun t => ⟨fun _ => signal s t, fun _ => bounded_signal s t⟩,
    (measurable_pi_lambda _ (fun _ => measurable_signal s)).subtype_mk⟩

def programInput (s : List Segment) : Input 1 := inputOf (programRaw s)

@[simp] theorem duration_nil : duration [] = 0 := rfl

@[simp] theorem duration_cons (s : Segment) (ss : List Segment) : duration (s::ss) = s.duration + duration ss := rfl

theorem signal_append_before (a b : List Segment) (t : ℝ) (ht : 0 ≤ t) (h : t < duration a) :
    signal (a++b) t = signal a t := by
  induction a generalizing t with
  | nil => simp at h; linarith
  | cons s a ih =>
    simp only [List.cons_append, signal]
    split_ifs with hs
    · rfl
    · apply ih _ (sub_nonneg.mpr (le_of_not_gt hs))
      simpa only [duration_cons, NNReal.coe_add, sub_lt_iff_lt_add, add_comm] using h

theorem signal_append_after (a b : List Segment) (t : ℝ) (ht : (duration a : ℝ) ≤ t) :
    signal (a++b) t = signal b (t-duration a) := by
  induction a generalizing t with
  | nil => simp
  | cons s a ih =>
    simp only [duration_cons, NNReal.coe_add] at ht ⊢
    have hs : (s.duration:ℝ) ≤ t := (le_add_of_nonneg_right (b := (duration a : ℝ)) (duration a).2).trans ht
    simp only [List.cons_append, signal, if_neg hs.not_gt]
    rw [ih (t-s.duration) (by linarith)]
    congr 1
    ring

def endpoint {r : ℕ} (Z : Predictor r 1) (s : List Segment) : State r :=
  Z.trajectory (programInput s) (duration s)

def guard (H : ℝ≥0) : Segment := ⟨2 * H, fun _ => 0, measurable_const, by simp⟩

def writeSegment {d : ℕ} (H : ℝ≥0) (p : WriteSphere d) : Segment :=
  ⟨H, write H p, measurable_write H p, abs_write_le H p⟩

/-- List entries put the most recent choice first. The physical segments
are in forward time. `plus = false` changes only the writes. -/
def program {d : ℕ} (H : ℝ≥0) (plus : Bool) : List (WriteSphere d) → List Segment
  | [] => []
  | p :: ps => program H plus ps ++ [guard H, writeSegment H (if plus then p else -p), writeSegment H p]

@[simp] theorem duration_append (s t : List Segment) : duration (s++t) = duration s + duration t := by
  simp [duration]

theorem duration_program {d : ℕ} (H : ℝ≥0) (plus : Bool) (ps : List (WriteSphere d)) :
    duration (program H plus ps) = ps.length * (4*H) := by
  induction ps with
  | nil => simp [program, duration]
  | cons p ps ih =>
    simp only [program, duration_append, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    simp [duration, guard, writeSegment]
    ring

private theorem program_starts_with_guard {d : ℕ} (H : ℝ≥0) (side : Bool)
    (p : WriteSphere d) (ps : List (WriteSphere d)) :
    ∃ ss, program H side (p::ps) = guard H :: ss := by
  induction ps generalizing p with
  | nil => exact ⟨_,rfl⟩
  | cons q ps ih =>
    obtain ⟨ss,hss⟩ := ih q
    rw [program, hss]
    exact ⟨_,rfl⟩

theorem program_zero_of_neg {d : ℕ} (H : ℝ≥0) (side : Bool) (ps : List (WriteSphere d))
    {t : ℝ} (ht : t < 0) : signal (program H side ps) t = 0 := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    obtain ⟨ss,hss⟩ := program_starts_with_guard H side p ps
    rw [hss]
    simp only [signal]
    split_ifs with h
    · rfl
    · exact (h (lt_of_lt_of_le ht (guard H).duration.2)).elim

theorem signal_zero_after_duration (s : List Segment) {t : ℝ} (ht : (duration s : ℝ) ≤ t) :
    signal s t = 0 := by simpa [signal] using signal_append_after s [] t ht

/-- ODE continuity needed by a single antipodal write: the prefix is fixed. -/
def WriteEndpointContinuous {r d : ℕ} (Z : Predictor r 1) (H : ℝ≥0) : Prop :=
  ∀ s : List Segment, Continuous (fun p : WriteSphere d => endpoint Z (s ++ [writeSegment H p]))

/-- ODE uniqueness to continue two attainable states through a common suffix. -/
def CommonContinuation {r : ℕ} (Z : Predictor r 1) : Prop :=
  ∀ s t w : List Segment, duration s = duration t → endpoint Z s = endpoint Z t →
    endpoint Z (s++w) = endpoint Z (t++w)

/-- Each branch's comparison error with the ideal accumulator is deducted
before asserting a gap for the two physical observations. -/
theorem physical_gap {γ H μ R d idealPlus idealMinus yPlus yMinus : ℝ}
    (hγ : 0 < γ) (ht : R*H = 1/4) (hm : R*d*μ ≤ 1/1024)
    (hideal : 2 * Real.exp (-1) * γ * R * H ≤ idealPlus - idealMinus)
    (hplus : |yPlus - idealPlus| ≤ γ * 8 * R * d * μ)
    (hminus : |yMinus - idealMinus| ≤ γ * 8 * R * d * μ) : γ/8 < yPlus-yMinus := by
  have hexp : (1:ℝ)/3 < Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (Real.exp_pos _) Real.exp_one_lt_three
  have hfloor : γ/6 < 2 * Real.exp (-1) * γ * R * H := by
    calc γ/6 < 2 * Real.exp (-1) * γ * (1/4) := by nlinarith [mul_pos (sub_pos.mpr hexp) hγ]
         _ = 2 * Real.exp (-1) * γ * R * H := by rw [← ht]; ring
  have herr : γ * 8 * R * d * μ ≤ γ / 128 := by nlinarith [mul_nonneg hγ.le (sub_nonneg.mpr hm)]
  have hp := (abs_le.mp hplus).1
  have hn := (abs_le.mp hminus).2
  linarith

/-- A shared terminal predictor state contradicts simultaneous accuracy as
soon as the physical plant's gap strictly exceeds twice the tolerance. -/
theorem cannot_track_pair {n r : ℕ} (P : Ensemble n 1) (Z : Predictor r 1)
    {a b : Input 1} {t : ℝ≥0} {ε : ℝ} (heq : Z.trajectory a t = Z.trajectory b t)
    (hgap : 2*ε < output P a t - output P b t) :
    ¬ (∀ u τ, |Z.readout (Z.trajectory u (τ : ℝ≥0)) - output P u τ| ≤ ε) := by
  intro h
  have ha := (abs_le.mp (h a t)).1
  have hb := (abs_le.mp (h b t)).2
  rw [heq] at ha
  linarith

end PredictiveMemory.Replay
