import PredictiveMemory.BExperimentBankCalibration

/-! At physical rest, the executed array path is exact on every pass.
The interval in between two moving passes and each bank's final guard reset
the position and velocity to zero. -/
noncomputable section
open Real Set MeasureTheory
open scoped NNReal BigOperators
namespace PredictiveMemory.CubicExperiment.Calendar
open PreparedPath Replay
variable {k S : ℕ}

structure LaneSettings (D : ScoreDesign k S) (T lo root lane : ℝ) : Prop where
  geometry : PatchGeometry D T lo root
  margin : 1 ≤ T
  lane_pos : 0 < lane
  lane_le : lane ≤ 1/20
  root_inside : Icc lo (lo+root) ⊆ Ioo (-lane) lane
  marker_power : ∀ j < k, ∀ τ t, |(markerPulse lane τ (T*D.width j/lane)).drive t| ≤ 1/4
  marker_displacement : ∀ j < k, ∀ τ t, |(markerPulse lane τ (T*D.width j/lane)).displacement t| ≤ D.width j/8
  leaf_duration : 2*((7/4:ℝ)*T*(D.width k/(2*lane)))+D.width k/(2*lane) ≤ 1/32
  leaf_displacement : (D.width k/(2*lane))^2/5 ≤ D.width k/8
  marker_velocity : ∀ j < k, D.width j/4 ≤ D.velocityWidth
  leaf_velocity : D.width k/(20*lane) ≤ D.velocityWidth

theorem LaneSettings.array_bound {D : ScoreDesign k S} {T lo root lane : ℝ} (s : LaneSettings D T lo root lane)
    {J : ℕ} {P : ℝ} (hP : 4 < P) (v : Fin (J*S) → ℝ) (hv : ∀ i, |v i| ≤ 1) (t : ℝ) :
    |(arrayPath D J P T lane v).drive t| ≤ 1 := by
  let A := arrayPath D J P T lane v
  change |val A .drive t| ≤ 1
  by_cases h : ∃ i : Fin J, t-i.val*P ∈ Icc (0:ℝ) 4
  · obtain ⟨i,hi⟩ := h
    rw [arrayPath_on s.geometry s.margin s.lane_pos (s.root_inside.trans Ioo_subset_Icc_self) hP v i hi]
    apply le_trans (localPass_drive s.geometry s.margin s.lane_pos s.lane_le _ (fun l => hv _) s.marker_power s.leaf_duration _)
    norm_num
  · push_neg at h
    rw [arrayPath_quiet s.geometry s.margin s.lane_pos (s.root_inside.trans Ioo_subset_Icc_self) v h]
    norm_num

theorem LaneSettings.initial {D : ScoreDesign k S} {T lo root lane : ℝ} (s : LaneSettings D T lo root lane)
    {J : ℕ} {P : ℝ} (hP : 4 < P) (v : Fin (J*S) → ℝ) :
    (arrayPath D J P T lane v).displacement 0=0 ∧ (arrayPath D J P T lane v).speed 0=0 := by
  have hzero (c : Component) (hn : val (nominal lane) c 0=0) : val (arrayPath D J P T lane v) c 0=0 := by
    rw [arrayPath_val]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i.val=0
    · rw [hi,Nat.cast_zero,zero_mul,sub_zero]
      rw [localPass_plain D s.margin s.lane_pos _ c _]
      · exact hn
      · intro p hx
        have h := chart_central s.lane_pos (Ioo_subset_Icc_self (s.root_inside (s.geometry.bounds p hx)))
        norm_num at h
    · apply localPass_off s.geometry s.margin s.lane_pos (s.root_inside.trans Ioo_subset_Icc_self)
      intro H
      have h₀ : 0 < (i.val:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi
      nlinarith [mul_pos h₀ (show 0 < P by linarith),H.1]
  exact ⟨hzero .pos (nominal_before le_rfl lane).1,hzero .speed (nominal_before le_rfl lane).2⟩

theorem LaneSettings.parked {D : ScoreDesign k S} {T lo root lane : ℝ} (s : LaneSettings D T lo root lane)
    {J : ℕ} {P : ℝ} (hP : 4 < P) (v : Fin (J*S) → ℝ) {t : ℝ} (ht : J*P ≤ t) (c : Component) :
    val (arrayPath D J P T lane v) c t=0 := by
  apply arrayPath_quiet s.geometry s.margin s.lane_pos (s.root_inside.trans Ioo_subset_Icc_self)
  intro i h
  have hn : (i.val:ℝ)+1 ≤ J := by exact_mod_cast i.isLt
  nlinarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ P by linarith),h.2]

/-- The true (unclipped) output on an arbitrary cycle of either actual
bank segment. A genuine common prefix has no influence after physical rest. -/
theorem LaneSettings.executed_pass {D : ScoreDesign k S} {T lo root lane : ℝ} (s : LaneSettings D T lo root lane)
    {J : ℕ} {P : ℝ} (hP : 4 < P) (v : Fin (J*S) → ℝ) (hv : ∀ i, |v i| ≤ 1)
    (L : ℝ≥0) (ss vv : List Segment) (hs : position (programInput ss) (duration ss)=0)
    (hvs : velocity (programInput ss) (duration ss)=0) (i : Fin J) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) L) (hi : t-i.val*P ∈ Icc (0:ℝ) 4) :
    let A := arrayPath D J P T lane v
    let u := programInput ((ss++[A.segment L])++vv)
    let p := localPass D T lane (fun l => v (finProdFinEquiv (i,l)))
    position u ((duration ss:ℝ)+t)=p.displacement (t-i.val*P) ∧
      velocity u ((duration ss:ℝ)+t)=p.speed (t-i.val*P)/2 := by
  let A := arrayPath D J P T lane v
  have h₀ := s.initial hP v
  have h := A.executed L ss vv hs hvs h₀.1 h₀.2 (fun t _ => s.array_bound hP v hv t) ht
  have hq := arrayPath_on s.geometry s.margin s.lane_pos (s.root_inside.trans Ioo_subset_Icc_self) hP v i hi
  exact ⟨h.1.trans (hq .pos),h.2.trans (congrArg (·/2) (hq .speed))⟩

theorem LaneSettings.executed_acc {D : ScoreDesign k S} {T lo root lane : ℝ} (s : LaneSettings D T lo root lane)
    {J : ℕ} {P : ℝ} (hP : 4 < P) (v : Fin (J*S) → ℝ) (hv : ∀ i, |v i| ≤ 1)
    (L : ℝ≥0) (ss vv : List Segment) (hs : position (programInput ss) (duration ss)=0)
    (hvs : velocity (programInput ss) (duration ss)=0) (i : Fin J) :
    let A := arrayPath D J P T lane v
    let u := programInput ((ss++[A.segment L])++vv)
    let p := localPass D T lane (fun l => v (finProdFinEquiv (i,l)))
    ∀ᵐ q, q ∈ Icc (duration ss:ℝ) ((duration ss:ℝ)+L) →
      q-duration ss-i.val*P ∈ Icc (0:ℝ) 4 →
        ScoreDesign.terminalMark u q = p.acceleration (q-duration ss-i.val*P) := by
  let A := arrayPath D J P T lane v
  have h₀ := s.initial hP v
  filter_upwards [A.executed_mark L ss vv hs hvs h₀.1 h₀.2 (fun t _ => s.array_bound hP v hv t)] with q h ht hi
  exact (h ht).trans (arrayPath_on s.geometry s.margin s.lane_pos (s.root_inside.trans Ioo_subset_Icc_self) hP v i hi .acc)

end PredictiveMemory.CubicExperiment.Calendar
