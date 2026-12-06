import PredictiveMemory.Translation
import PredictiveMemory.IdealReplay
import PredictiveMemory.DelayError

/-! Error for each finite-kernel branch and the observed terminal separation
for any list of signed writes followed by their respective common replays. -/

noncomputable section
open Set MeasureTheory
open scoped NNReal

namespace PredictiveMemory
open Bilinear

private def programWave {d : ℕ} (H : ℝ≥0) (side : Bool) (ps : List (Replay.WriteSphere d)) :=
  Wave.ofRaw (Replay.programRaw (Replay.program H side ps))

private theorem program_physical_error {d : ℕ} (hd : 0 < d) (K : DelayKernel) (H : ℝ≥0)
    (hH : 0 < H) (side : Bool) (ps : List (Replay.WriteSphere d)) :
    |output (population K) (Replay.programInput (Replay.program H side ps)) 1
      - (programWave H side ps).ideal K H 1|
      ≤ gain K * 8 * ps.length * d * K.moment H := by
  rw [Replay.programInput, Wave.raw_output]
  have he := Wave.physical_delay_error K (programWave H side ps) H (8 * (ps.length : ℝ) * d)
    (fun _ hs => Replay.program_zero_of_neg H side ps hs) (fun s _ => Replay.program_translation hd hH side ps s)
  simpa only [NNReal.coe_one, mul_assoc, programWave] using he

/-- Every list of writes yields a strict gap between the two finite ODE plant
outputs, at the same time one. The kernel is fixed independently of the list. -/
theorem physical_gap_for_programs {d : ℕ} (hd : 0 < d) (K : DelayKernel) (H : ℝ≥0)
    (hH : 0 < H) (ps : List (Replay.WriteSphere d))
    (hRH : (ps.length : ℝ) * (H : ℝ) = 1/4)
    (hμ : (ps.length : ℝ) * (d : ℝ) * K.moment H ≤ 1/1024) :
    gain K / 8 < output (population K) (Replay.programInput (Replay.program H true ps)) 1
       - output (population K) (Replay.programInput (Replay.program H false ps)) 1 := by
  have ht : (ps.length : ℝ) * (4 * (H : ℝ)) = 1 := by linarith
  exact Replay.physical_gap (gain_pos K) hRH hμ (Replay.ideal_replay_gap K H hH ps ht)
    (program_physical_error hd K H hH true ps) (program_physical_error hd K H hH false ps)

end PredictiveMemory
