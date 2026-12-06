import PredictiveMemory.UpperGates
import PredictiveMemory.UpperCell

/-! One register during a periodic bank schedule. A cell has one recording
interval inside the two-H window and shares its bank's idle reset. -/
noncomputable section
open Set Metric MeasureTheory Real
open scoped NNReal
namespace PredictiveMemory.Upper

def recordGate (H offset delta width origin t : ℝ) :=
  gateTrain (3*H) (offset+delta/2) (delta/2) width (t-origin)

def resetGate (H scale origin t : ℝ) :=
  scale * gateTrain (3*H) (5*H/2) (H/2) (H/4) (t-origin)

def cycleStart (H origin : ℝ) (k : ℕ) := origin + (3*H)*k

structure CellTiming (χ ρ : ℝ → ℝ) (H origin offset delta width scale : ℝ) : Prop where
  before : ∀ t < origin, χ t = 0 ∧ ρ t = 0
  early : ∀ k t, cycleStart H origin k ≤ t → t ≤ cycleStart H origin k+offset → χ t = 0
  late : ∀ k t, cycleStart H origin k+offset+delta ≤ t → t ≤ cycleStart H origin (k+1) → χ t = 0
  recording : ∀ k t, cycleStart H origin k+offset+width ≤ t →
    t ≤ cycleStart H origin k+offset+delta-width → χ t = 1
  no_reset : ∀ k t, cycleStart H origin k ≤ t → t ≤ cycleStart H origin k+2*H → ρ t = 0
  reset_mass : ∀ k, scale*H/2 ≤ ∫ s in (cycleStart H origin k+2*H)..(cycleStart H origin (k+1)), ρ s

theorem concrete_timing {H o d w scale : ℝ} (hH : 0 < H) (ho : 0 ≤ o) (hd : 0 < d)
    (hb : o+d ≤ 2*H) (hw : 0 < w) (hscale : 0 ≤ scale) (origin : ℝ) :
    CellTiming (recordGate H o d w origin) (resetGate H scale origin) H origin o d w scale := by
  have hnext (k : ℕ) : cycleStart H origin (k+1) = cycleStart H origin k+3*H := by
    simp [cycleStart, mul_add,add_assoc]
  have rec0 (k : ℕ) {t : ℝ} (hlo : cycleStart H origin k ≤ t) (hhi : t ≤ cycleStart H origin (k+1))
      (he : t ≤ cycleStart H origin k+o ∨ cycleStart H origin k+o+d ≤ t) :
      recordGate H o d w origin t = 0 := by
    apply gateTrain_outside_cell (k:=k) (by positivity) hw (by linarith) (by linarith)
    · dsimp [cycleStart] at hlo; linarith
    · dsimp [cycleStart] at hhi; linarith
    · dsimp [cycleStart] at he; rcases he with h|h <;> [left;right] <;> linarith
  have erase0 (k : ℕ) {t : ℝ} (hlo : cycleStart H origin k ≤ t) (hhi : t ≤ cycleStart H origin k+2*H) :
      resetGate H scale origin t = 0 := by
    unfold resetGate
    rw [gateTrain_outside_cell (k:=k) (by positivity) (by positivity) (by linarith) (by linarith),mul_zero]
    · dsimp [cycleStart] at hlo; linarith
    · dsimp [cycleStart] at hhi; push_cast; linarith
    · left; dsimp [cycleStart] at hhi; linarith
  have erase1 (k : ℕ) {t : ℝ} (hlo : cycleStart H origin k+9*H/4 ≤ t)
      (hhi : t ≤ cycleStart H origin k+11*H/4) : resetGate H scale origin t = scale := by
    unfold resetGate
    rw [gateTrain_one (k:=k) (by positivity),mul_one]
    rw [abs_le]; dsimp [cycleStart] at hlo hhi; constructor <;> linarith
  have ce : Continuous (resetGate H scale origin) :=
    continuous_const.mul ((gateTrain_regular (3*H) (5*H/2) (H/2) (H/4)).continuous.comp (continuous_id.sub continuous_const))
  have hn (t : ℝ) : 0 ≤ resetGate H scale origin t := mul_nonneg hscale (gateTrain_bounds ..).1
  refine ⟨?_,?_,?_,?_,fun k _ => erase0 k,?_⟩
  · intro t ht
    have he {c r w' : ℝ} (hc : r ≤ c) (hw' : 0 < w') :
        gateTrain (3*H) c r w' (t-origin) = 0 := by
      apply gateTrain_zero hw'
      intro k
      apply le_trans _ (neg_le_abs _)
      linarith [mul_nonneg (by positivity : 0 ≤ 3*H) (Nat.cast_nonneg (α:=ℝ) k)]
    exact ⟨he (by linarith) hw,by unfold resetGate; rw [he (by linarith) (by positivity),mul_zero]⟩
  · exact fun k t hl hh => rec0 k hl (by rw [hnext]; linarith) (Or.inl hh)
  · exact fun k t hl hh => rec0 k (by linarith) hh (Or.inr hl)
  · intro k t hl hh
    apply gateTrain_one hw k
    rw [abs_le]; dsimp [cycleStart] at hl hh; constructor <;> linarith
  · intro k
    let b := cycleStart H origin k
    have hmiddle : (∫ s in (b+9*H/4)..(b+11*H/4), resetGate H scale origin s) = scale*H/2 := by
      rw [intervalIntegral.integral_congr (g:=fun _ => scale) (by
        rw [uIcc_of_le (by linarith)]; exact fun s hs => erase1 k hs.1 hs.2)]
      simp; ring
    rw [← hmiddle,hnext]
    apply intervalIntegral.integral_mono_interval (by dsimp [b]; linarith)
      (by linarith) (by dsimp [b]; linarith) (.of_forall hn) (ce.intervalIntegrable ..)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem OnCell.constant {x f : ℝ → E} {a b : ℝ} (hx : OnCell x f a b)
    (h : ∀ s ∈ Icc a b, f s = 0) {t : ℝ} (ht : t ∈ Icc a b) : x t = x a := by
  have he : EqOn f (fun _ => 0) (uIcc a t) := by
    rw [uIcc_of_le ht.1]; exact fun s hs => h s ⟨hs.1,hs.2.trans ht.2⟩
  rw [hx.eqn _ ht,intervalIntegral.integral_congr he,intervalIntegral.integral_zero,add_zero]

theorem OnCell.norm_bound {x f : ℝ → E} {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (hx : OnCell x f a b) (h : ∀ s ∈ Icc a b, ‖f s‖ ≤ K*‖x s‖)
    {t : ℝ} (ht : t ∈ Icc a b) : ‖x t‖ ≤ ‖x a‖*exp (K*(t-a)) := by
  have hh := Replay.trajectory_comparison (y:=fun _ => (0:E)) (g:=fun _ => (0:E)) (e:=fun _ => (0:ℝ))
    hab hK hx.continuousOn continuousOn_const hx.integrable intervalIntegrable_const intervalIntegrable_const
    (fun _ => le_rfl) hx.eqn (by simp) (.of_forall (by simpa using h)) t ht
  simpa using hh

end PredictiveMemory.Upper
