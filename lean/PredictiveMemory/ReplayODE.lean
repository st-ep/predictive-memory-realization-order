import PredictiveMemory.PredictorODE
import PredictiveMemory.Histories

noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace PredictiveMemory.Replay

private theorem programRaw_eq {a b : List Segment} {t : ℝ} (h : signal a t = signal b t) :
    (programRaw a).val t = (programRaw b).val t := Subtype.ext (funext fun _ => h)

private theorem programRaw_dist (a b : List Segment) (t : ℝ) :
    dist ((programRaw a).val t) ((programRaw b).val t) = |signal a t-signal b t| := by
  change ‖fun _ : Fin 1 => signal a t - signal b t‖ = _
  simp [Real.norm_eq_abs]

private theorem prefix_endpoint {r : ℕ} (Z : Predictor r 1) (a w : List Segment) :
    Z.trajectory (programInput (a++w)) (duration a) = endpoint Z a := by
  refine common_future_eq Z _ _ (a:=0) le_rfl (duration a).2 ((Z.initial _).trans (Z.initial _).symm) ?_
  filter_upwards [(volume : Measure ℝ).ae_ne (duration a : ℝ)] with t ht hmem
  exact programRaw_eq (signal_append_before a w t hmem.1 (lt_of_le_of_ne hmem.2 ht))

theorem commonContinuation {r : ℕ} (Z : Predictor r 1) : CommonContinuation Z := by
  intro a b w ht he
  have h : Z.trajectory (programInput (a++w)) (duration a) = Z.trajectory (programInput (b++w)) (duration a) :=
    (prefix_endpoint Z a w).trans (he.trans (by simpa [ht] using (prefix_endpoint Z b w).symm))
  have htime : (duration a : ℝ) ≤ duration (a++w) := by simp
  have hc := common_future_eq Z (programRaw (a++w)) (programRaw (b++w)) (duration a).2 htime h
    (.of_forall fun t hst => programRaw_eq (by rw [signal_append_after a w t hst.1, ht,
      signal_append_after b w t (ht ▸ hst.1)]))
  simpa [endpoint,programInput, duration_append, ht] using hc

private theorem write_distance {d : ℕ} (s : List Segment) (H : ℝ≥0) (p q : WriteSphere d) :
    (∫ t in (0:ℝ)..(duration s+H:ℝ≥0),
      dist ((programRaw (s++[writeSegment H p])).val t) ((programRaw (s++[writeSegment H q])).val t)) =
      ∫ t in (0:ℝ)..H, |write H p t-write H q t| := by
  let A := s++[writeSegment H p]; let B := s++[writeSegment H q]
  let e := fun t => dist ((programRaw A).val t) ((programRaw B).val t)
  have hf (a b : ℝ) : IntervalIntegrable e volume a b := control_dist_integrable _ _ _ _
  change (∫ t in (0:ℝ)..(duration s:ℝ)+H, e t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf 0 (duration s)) (hf (duration s) _)]
  have hpre : (∫ t in (0:ℝ)..(duration s:ℝ), e t) = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards [(volume : Measure ℝ).ae_ne (duration s : ℝ)] with t ht hmem
    rw [uIoc_of_le (show (0:ℝ) ≤ (duration s:ℝ) from (duration s).2)] at hmem
    simp [e,A,B,programRaw_dist, signal_append_before _ _ _ hmem.1.le (lt_of_le_of_ne hmem.2 ht)]
  rw [hpre,zero_add]
  calc (∫ t in (duration s:ℝ)..(duration s:ℝ)+H, e t) =
        ∫ t in (duration s:ℝ)..(duration s:ℝ)+H, |write H p (t-duration s)-write H q (t-duration s)| := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards [(volume : Measure ℝ).ae_ne ((duration s:ℝ)+H)] with t ht hmem
          rw [uIoc_of_le (show (duration s:ℝ) ≤ (duration s:ℝ)+H from le_add_of_nonneg_right H.2)] at hmem
          have hcut : t-(duration s:ℝ) < H := by linarith [lt_of_le_of_ne hmem.2 ht]
          simp [e,A,B,programRaw_dist,signal_append_after _ _ t hmem.1.le, signal,writeSegment,hcut]
      _ = _ := by
        simpa using intervalIntegral.integral_comp_sub_right (fun t => |write H p t-write H q t|)
          (a := (duration s:ℝ)) (b := (duration s:ℝ)+H) (duration s : ℝ)

theorem writeEndpointContinuous {r d : ℕ} (Z : Predictor r 1) (H : ℝ≥0) (hH : 0 < H) :
    WriteEndpointContinuous (d:=d) Z H := by
  intro s
  apply continuous_iff_continuousAt.mpr
  intro p
  let raw := fun q : WriteSphere d => programRaw (s++[writeSegment H q])
  let T := duration s + H
  obtain ⟨C,hC,hbound⟩ := local_endpoint_stability Z (raw p) T
  let e := fun q : WriteSphere d => ∫ t in (0:ℝ)..H, |write H q t-write H p t|
  have hlim : Tendsto (fun q => C * e q) (𝓝 p) (𝓝 0) := by
    simpa [e] using (write_l1_tendsto (show (0:ℝ) < H from hH) p).const_mul C
  have hsmall : ∀ᶠ q in 𝓝 p, C*e q < 1 := hlim.eventually (gt_mem_nhds zero_lt_one)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ hlim
  filter_upwards [hsmall] with q hq
  have he : (∫ t in (0:ℝ)..T, dist ((raw p).val t) ((raw q).val t)) = e q := by
    simpa only [raw,T,e,abs_sub_comm] using write_distance s H p q
  have hh := hbound (raw q)
  dsimp only at hh
  rw [he] at hh
  simpa [endpoint,raw,programInput,duration_append,duration,writeSegment,T,dist_comm] using hh hq

end PredictiveMemory.Replay
