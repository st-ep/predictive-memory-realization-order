import PredictiveMemory.Replay

/-! Reachable collisions in repeated cubic banks. Each fixed-duration bank
can have its own measurable write waveform and its own read/guard waveform.
Only the writes must depend continuously on the sphere parameter. -/

noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace PredictiveMemory.CubicExperiment
open Replay

/-- The distance accumulated while executing two scalar control programs. -/
private def controlDifference (a b : List Segment) (t : ℝ) : ℝ :=
  dist ((programRaw a).val t) ((programRaw b).val t)

private theorem controlDifference_eq (a b : List Segment) (t : ℝ) :
    controlDifference a b t = |signal a t - signal b t| := by
  change ‖fun _ : Fin 1 => signal a t - signal b t‖ = _
  simp [Real.norm_eq_abs]

private theorem common_prefix_integral (s a b : List Segment) (H : ℝ≥0) :
    (∫ t in (0 : ℝ)..((duration s : ℝ) + H),
      controlDifference (s ++ a) (s ++ b) t) =
    ∫ t in (0 : ℝ)..H, controlDifference a b t := by
  let e := controlDifference (s ++ a) (s ++ b)
  have hint (x y : ℝ) : IntervalIntegrable e volume x y := control_dist_integrable _ _ _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (duration s)) (hint (duration s) _)]
  have first : (∫ t in (0 : ℝ)..(duration s : ℝ), e t) = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards [volume.ae_ne (duration s : ℝ)] with t ht hmem
    rw [uIoc_of_le (show (0 : ℝ) ≤ duration s from (duration s).2)] at hmem
    simp [e, controlDifference_eq, signal_append_before _ _ t hmem.1.le
      (lt_of_le_of_ne hmem.2 ht)]
  rw [first, zero_add]
  calc
    _ = ∫ t in (duration s : ℝ)..((duration s : ℝ) + H),
          controlDifference a b (t-duration s) := by
      apply intervalIntegral.integral_congr_ae
      apply Eventually.of_forall
      intro t ht
      rw [uIoc_of_le (show (duration s : ℝ) ≤ (duration s : ℝ) + H from le_add_of_nonneg_right H.2)] at ht
      simp [e, controlDifference_eq, signal_append_after _ _ t ht.1.le]
    _ = _ := by
      rw [intervalIntegral.integral_comp_sub_right]
      simp

/-- The write occupies W units of time, including any prescribed rest. The
same read (including the rest of the bank) follows both antipodal writes. -/
structure Bank (d : ℕ) where
  writeTime : ℝ≥0
  readTime : ℝ≥0
  writes : WriteSphere d → List Segment
  reads : WriteSphere d → List Segment
  duration_write : ∀ p, duration (writes p) = writeTime
  duration_read : ∀ p, duration (reads p) = readTime
  writes_l1 : ∀ p, Tendsto (fun q => ∫ t in (0 : ℝ)..writeTime,
    dist ((programRaw (writes p)).val t) ((programRaw (writes q)).val t)) (𝓝 p) (𝓝 0)

/-- Appending a write to any already executed prefix gives a continuous
endpoint map for every locally Lipschitz predictor, from its actual initial state. -/
theorem Bank.continuous_endpoint {d r : ℕ} (B : Bank d) (Z : Predictor r 1)
    (s : List Segment) : Continuous (fun p => endpoint Z (s ++ B.writes p)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let a := fun q => programRaw (s ++ B.writes q)
  let T := duration s + B.writeTime
  obtain ⟨C, _, hc⟩ := local_endpoint_stability Z (a p) T
  let diff := fun q => ∫ t in (0 : ℝ)..B.writeTime, controlDifference (B.writes p) (B.writes q) t
  have hlim : Tendsto (fun q => C * diff q) (𝓝 p) (𝓝 0) := by
    simpa [diff, controlDifference] using (B.writes_l1 p).const_mul C
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with q hq
  have he : (∫ t in (0 : ℝ)..(T : ℝ), dist ((a p).val t) ((a q).val t)) = diff q :=
    common_prefix_integral s _ _ _
  have h := hc (a q)
  dsimp only at h
  rw [he] at h
  simpa only [a, T, endpoint, programInput, duration_append, B.duration_write,
    dist_comm (Z.trajectory _ _) (Z.trajectory _ _)] using h hq

/-- Parameters are kept in reverse chronological order. Physical segments
execute in chronological order, and the negative branch changes only the writes. -/
def Bank.history {d : ℕ} (B : Bank d) (plus : Bool) : List (WriteSphere d) → List Segment
  | [] => []
  | p :: ps => (B.history plus ps ++ B.writes (if plus then p else -p)) ++ B.reads p

theorem Bank.duration_history {d : ℕ} (B : Bank d) (side : Bool) (ps : List (WriteSphere d)) :
    duration (B.history side ps) = ps.length * (B.writeTime + B.readTime) := by
  induction ps with
  | nil => simp [Bank.history]
  | cons p ps ih =>
    simp only [Bank.history, duration_append, ih, B.duration_write, B.duration_read, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    ring

/-- The population and the bank waveforms can be fixed before choosing the
simulator. Each new write starts from the two histories' common reachable
state, and the common read and guard preserve the endpoint collision. -/
theorem Bank.collision {d r : ℕ} (B : Bank d) (Z : Predictor r 1) (hr : r < d) (R : ℕ) :
    ∃ ps : List (WriteSphere d), ps.length = R ∧
      endpoint Z (B.history true ps) = endpoint Z (B.history false ps) := by
  induction R with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ R ih =>
    obtain ⟨ps, hlen, he⟩ := ih
    let a := B.history true ps
    let b := B.history false ps
    have ht : duration a = duration b := by simp [a, b, B.duration_history]
    obtain ⟨p, hp⟩ := antipodal_endpoint hr _ (B.continuous_endpoint Z a)
    have eq_write := hp.trans (commonContinuation Z a b (B.writes (-p)) ht he)
    have tw : duration (a ++ B.writes p) = duration (b ++ B.writes (-p)) := by
      simp [duration_append, B.duration_write, ht]
    exact ⟨p::ps, by simp [hlen], commonContinuation Z _ _ (B.reads p) tw eq_write⟩

/-- After the last write the two control programs agree pointwise for the
whole common continuation, including times past their terminal observation. -/
theorem Bank.common_final_read {d : ℕ} (B : Bank d) (p : WriteSphere d)
    (ps : List (WriteSphere d)) (t : ℝ)
    (ht : (ps.length : ℝ) * (B.writeTime + B.readTime : ℝ≥0) + B.writeTime ≤ t) :
    signal (B.history true (p :: ps)) t = signal (B.history false (p :: ps)) t := by
  have hd (side : Bool) : (duration (B.history side ps ++ B.writes (if side then p else -p)) : ℝ) =
      (ps.length : ℝ) * (B.writeTime + B.readTime : ℝ≥0) + B.writeTime := by
    simp [B.duration_history, B.duration_write]
  have tail (side : Bool) : signal (B.history side (p :: ps)) t =
      signal (B.reads p) (t - ((ps.length : ℝ) * (B.writeTime + B.readTime : ℝ≥0) + B.writeTime)) := by
    unfold Bank.history
    rw [signal_append_after _ _ t ((hd side).trans_le ht), hd side]
  exact (tail true).trans (tail false).symm

/-- It suffices to prove the signed score estimate on all lists of parameters.
Both histories returned here are constructed from admissible control segments
and are observed at the same time, fixed before the candidate predictor. -/
theorem Bank.colliding_inputs_of_signed_gap {d : ℕ} (B : Bank d) (R : ℕ)
    (Y : Input 1 → ℝ≥0 → ℝ) (gain : ℝ)
    (hgain : ∀ ps : List (WriteSphere d), ps.length = R →
      gain ≤ Y (programInput (B.history true ps)) (R * (B.writeTime + B.readTime)) -
        Y (programInput (B.history false ps)) (R * (B.writeTime + B.readTime)))
    {r : ℕ} (Z : Predictor r 1) (hr : r < d) :
    ∃ u v : Input 1, Z.trajectory u (R * (B.writeTime + B.readTime) : ℝ≥0) =
        Z.trajectory v (R * (B.writeTime + B.readTime) : ℝ≥0) ∧
      gain ≤ Y u (R * (B.writeTime + B.readTime)) - Y v (R * (B.writeTime + B.readTime)) := by
  obtain ⟨ps, hlen, he⟩ := B.collision Z hr R
  exact ⟨_, _, by simpa only [endpoint, B.duration_history, hlen] using he, hgain ps hlen⟩

end PredictiveMemory.CubicExperiment
