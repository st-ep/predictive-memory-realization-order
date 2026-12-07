import PredictiveMemory.Consequences
import PredictiveMemory.Handoff
import PredictiveMemory.Peak
import PredictiveMemory.PhysicalReplay
import PredictiveMemory.Replay

/-!
# Section 3. The physical two-state separation

The kernel is chosen before the candidate predictor. The predictor determines
the antipodal writes in each round. Equality of its terminal states and the
physical output gap are evaluated on the same two programs at time one.
-/

noncomputable section
open Set MeasureTheory
open scoped NNReal

namespace PredictiveMemory
open Bilinear

/-- For this physical population every predictor below dimension d collides
on two admissible inputs with terminal output gap strictly greater than γ/8. -/
theorem collision_for_kernel {R d : ℕ} (K : DelayKernel) (H : ℝ≥0) (hH : 0 < H)
    (hRH : (R : ℝ) * (H : ℝ) = 1/4)
    (hμ : (R : ℝ) * (d : ℝ) * K.moment H ≤ 1/1024)
    {r : ℕ} (hr : r < d) (Z : Predictor r 1) :
    ∃ u v : Input 1, Z.trajectory u 1 = Z.trajectory v 1 ∧
      gain K / 8 < |output (population K) u 1 - output (population K) v 1| := by
  obtain ⟨ps, hlen, heq⟩ := Replay.equal_endpoints hr Z H hH R
  have ht : (ps.length : ℝ) * (4 * (H : ℝ)) = 1 := by rw [hlen]; linarith
  have hdur (b : Bool) : Replay.duration (Replay.program H b ps) = 1 := by
    apply NNReal.eq
    simpa [Replay.duration_program] using ht
  refine ⟨Replay.programInput (Replay.program H true ps),
    Replay.programInput (Replay.program H false ps), ?_, ?_⟩
  · simpa only [Replay.endpoint, hdur] using heq
  · exact (physical_gap_for_programs (by omega : 0 < d) K H hH ps
      (by simpa only [hlen] using hRH) (by simpa only [hlen] using hμ)).trans_le (le_abs_self _)

/-- Finite populations with physical separation for every round count and
positive dimension demand, using the unit sphere in ℝᵈ for the writes. -/
theorem separating_round_plants : HasRoundPlants := by
  intro R d hR hd
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  let H : ℝ≥0 := ⟨1/(4*(R:ℝ)), by positivity⟩
  have hH : 0 < H := show (0:ℝ) < 1/(4*(R:ℝ)) by positivity
  have hRH : (R : ℝ) * (H : ℝ) = 1/4 := by
    change (R:ℝ) * (1/(4*R)) = 1/4
    field_simp
  let C : ℝ := (R : ℝ) * (d : ℝ)
  have hC : 0 < C := mul_pos hR' (Nat.cast_pos.mpr hd)
  obtain ⟨K, hk⟩ := exists_delay_kernel H (min (H:ℝ) ((1/1024)/C)) hH
    (lt_min (show (0:ℝ) < H from hH) (div_pos (by norm_num) hC))
  have hmH : K.moment H ≤ H := hk.trans (min_le_left _ _)
  have hmC : C * K.moment H ≤ 1/1024 := by
    rw [mul_comm]; exact (le_div_iff₀ hC).mp (hk.trans (min_le_right _ _))
  refine ⟨population K, gain K, gain_pos K, gain_le_one K, population_peak K,
    (handoff K H).mono ?_, ⟨_, population_exact K⟩, ?_⟩
  · calc
      gain K * ((H:ℝ) + K.moment H) ≤ gain K * ((H:ℝ) + H) :=
        mul_le_mul_of_nonneg_left (by linarith) (gain_pos K).le
      _ = gain K / (2 * (R:ℝ)) := by
        change gain K * (1/(4*(R:ℝ)) + 1/(4*(R:ℝ))) = _
        field_simp
        ring
  · intro r hr Z
    exact collision_for_kernel K H hH hRH hmC hr Z

/-- One-number handoff at one 2048th of peak, unbounded online order at one
32nd of that same peak. -/
theorem twoState_fixedRatio : FixedRatioClause := fixedRatio_of_roundPlants separating_round_plants

/-- The two-state separation, Proposition 1.1 of the paper, with one sequence
before every fixed positive rescaling of the handoff tolerance. -/
theorem twoState_every_fixed_c : TwoStateClause := twoState_of_roundPlants separating_round_plants

end PredictiveMemory
