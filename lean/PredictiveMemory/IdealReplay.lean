import PredictiveMemory.Histories
import PredictiveMemory.DelayError

/-! Point-delay comparison on the two actual programs. All integrals are
taken at absolute times; the common read on both branches has sign +W.
Endpoints and polynomial roots are Lebesgue null. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped NNReal Topology

namespace PredictiveMemory.Replay

private def endTime {d : ℕ} (H : ℝ≥0) (ps : List (WriteSphere d)) : ℝ :=
  (ps.length : ℝ) * (4 * (H : ℝ))

private theorem endTime_nonneg {d : ℕ} (H : ℝ≥0) (ps : List (WriteSphere d)) :
    0 ≤ endTime H ps := by unfold endTime; positivity

private theorem endTime_cons {d : ℕ} (H : ℝ≥0) (p : WriteSphere d) (ps : List (WriteSphere d)) :
    endTime H (p :: ps) = endTime H ps + 4*H := by simp [endTime]; ring

private theorem duration_eq_endTime {d : ℕ} (H : ℝ≥0) (b : Bool) (ps : List (WriteSphere d)) :
    (duration (program H b ps) : ℝ) = endTime H ps := by simp [duration_program, endTime]

private theorem signal_before_of_zero_negative (a b : List Segment)
    (hneg : ∀ t : ℝ, t < 0 → signal b t = 0) (t : ℝ) (ht : t < duration a) :
    signal (a ++ b) t = signal a t := by
  induction a generalizing t with
  | nil => simpa [signal] using hneg t (by simpa using ht)
  | cons s a ih =>
    simp only [List.cons_append, signal]
    split_ifs with hs
    · rfl
    · apply ih
      simpa only [duration_cons, NNReal.coe_add, sub_lt_iff_lt_add, add_comm] using ht

private theorem round_before {d : ℕ} (H : ℝ≥0) (b : Bool) (p : WriteSphere d)
    (ps : List (WriteSphere d)) {t : ℝ} (ht : t < endTime H ps) :
    signal (program H b (p :: ps)) t = signal (program H b ps) t := by
  apply signal_before_of_zero_negative
  · intro s hs
    simp [signal, guard, show s < 2*(H:ℝ) by linarith [H.coe_nonneg]]
  · simpa [duration_eq_endTime] using ht

private theorem round_after {d : ℕ} (H : ℝ≥0) (b : Bool) (p : WriteSphere d)
    (ps : List (WriteSphere d)) {t : ℝ} (ht : endTime H ps ≤ t) :
    signal (program H b (p :: ps)) t =
      if t - endTime H ps < 2*H then 0 else
      if t - endTime H ps - 2*H < H then write H (if b then p else -p) (t-endTime H ps-2*H) else
      if t - endTime H ps - 2*H - H < H then write H p (t-endTime H ps-2*H-H) else 0 := by
  rw [program, signal_append_after _ _ t (by simpa [duration_eq_endTime] using ht)]
  simp [duration_eq_endTime, signal, guard, writeSegment]

private def productAt (l : List Segment) (H t : ℝ) : ℝ := signal l t * signal l (t-H)

private def weighted (l : List Segment) (H t : ℝ) := exp (t-1) * productAt l H t

private def gap {d : ℕ} (H : ℝ≥0) (ps : List (WriteSphere d)) (t : ℝ) :=
  weighted (program H true ps) H t - weighted (program H false ps) H t

private theorem weighted_int (l : List Segment) (H a b : ℝ) :
    IntervalIntegrable (weighted l H) volume a b := by
  have hi : IntervalIntegrable (productAt l H) volume a b := by
    rw [intervalIntegrable_iff']
    apply IntegrableOn.of_bound (isCompact_uIcc.measure_lt_top)
      ((measurable_signal l).mul ((measurable_signal l).comp (measurable_id.sub measurable_const))).aestronglyMeasurable 1
    exact .of_forall fun s => by
      change |signal l s * signal l (s-H)| ≤ _
      rw [abs_mul]
      simpa using mul_le_mul (bounded_signal l s) (bounded_signal l (s-H)) (abs_nonneg _) zero_le_one
  exact hi.continuousOn_mul (by fun_prop)

private theorem gap_int {d : ℕ} (H : ℝ≥0) (ps : List (WriteSphere d)) (a b : ℝ) :
    IntervalIntegrable (gap H ps) volume a b :=
  (weighted_int _ _ _ _).sub (weighted_int _ _ _ _)

private theorem gap_before {d : ℕ} (H : ℝ≥0) (p : WriteSphere d)
    (ps : List (WriteSphere d)) {t : ℝ} (ht : t < endTime H ps) :
    gap H (p::ps) t = gap H ps t := by
  have hs : t - H < endTime H ps := by linarith [H.coe_nonneg]
  simp only [gap, weighted, productAt, round_before H _ p ps ht, round_before H _ p ps hs]

private theorem gap_guard_write {d : ℕ} (H : ℝ≥0) (p : WriteSphere d)
    (ps : List (WriteSphere d)) {t : ℝ} (hl : endTime H ps ≤ t) (hu : t < endTime H ps + 3*H) :
    gap H (p::ps) t = 0 := by
  by_cases hg : t < endTime H ps + 2*H
  · have h' : t - endTime H ps < 2*H := by linarith
    simp [gap, weighted, productAt, round_after H _ p ps hl, h']
  · have he : endTime H ps ≤ t - H := by linarith [H.coe_nonneg]
    have h' : (t - H) - endTime H ps < 2*H := by linarith
    simp [gap, weighted, productAt, round_after H _ p ps he, h']

private theorem gap_read {d : ℕ} (H : ℝ≥0) (p : WriteSphere d)
    (ps : List (WriteSphere d)) {t : ℝ} (hl : endTime H ps + 3*H ≤ t)
    (hu : t < endTime H ps + 4*H) :
    gap H (p::ps) t = 2 * exp (t-1) *
      (write H p (t-endTime H ps-3*H) * write H p (t-endTime H ps-3*H)) := by
  have hp := H.coe_nonneg
  have ht : endTime H ps ≤ t := by linarith
  have hs : endTime H ps ≤ t-H := by linarith
  have a : ¬ t-endTime H ps < 2*H := by linarith
  have b : ¬ t-endTime H ps-2*H < H := by linarith
  have c : t-endTime H ps-2*H-H < H := by linarith
  have a' : ¬ t-H-endTime H ps < 2*H := by linarith
  have b' : t-H-endTime H ps-2*H < H := by linarith
  simp only [gap, weighted, productAt, round_after H _ p ps ht, round_after H _ p ps hs,
    a,b,c,a',b', Bool.false_eq_true, ↓reduceIte, write_neg]
  rw [show t-endTime H ps-2*H-H = t-endTime H ps-3*H by ring,
    show t-H-endTime H ps-2*H = t-endTime H ps-3*H by ring]
  ring

private theorem integral_congr_Ico {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ᵐ t : ℝ, t ∈ Ico a b → f t = g t) : (∫ t in a..b, f t) = ∫ t in a..b, g t := by
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le hab, ← restrict_Ico_eq_restrict_Ioc]
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem measurableSet_Ico] with t ht hs using ht hs

private theorem integral_gap {d : ℕ} (H : ℝ≥0) (hH : 0 < H) (ps : List (WriteSphere d)) :
    2 * exp (-1) * ps.length * H ≤ ∫ t in (0 : ℝ)..endTime H ps, gap H ps t := by
  induction ps with
  | nil => simp [endTime]
  | cons p ps ih =>
    let a := endTime H ps
    let b := a + 3*(H:ℝ)
    let c := a + 4*(H:ℝ)
    have hH' : 0 < (H : ℝ) := hH
    have ha : 0 ≤ a := endTime_nonneg H ps
    have hab : a ≤ b := by dsimp [b]; linarith
    have hbc : b ≤ c := by dsimp [b,c]; linarith
    have he : endTime H (p::ps) = c := endTime_cons H p ps
    let g := gap H (p::ps)
    have hold : (∫ t in (0:ℝ)..a, g t) = ∫ t in (0:ℝ)..a, gap H ps t :=
      integral_congr_Ico ha (.of_forall fun _ ht => gap_before H p ps ht.2)
    have hzero : (∫ t in a..b, g t) = 0 := by
      convert integral_congr_Ico (f := g) (g := fun _ => 0) hab
        (.of_forall fun _ ht => gap_guard_write H p ps ht.1 ht.2) using 1
      simp
    have hread : (∫ t in b..c, g t) = ∫ t in b..c, 2 * exp (t-1) := by
      apply integral_congr_Ico hbc
      have hsq : ∀ᵐ t : ℝ, write H p (t-b) * write H p (t-b) = 1 := by
        have hm := (measurePreserving_add_right (volume : Measure ℝ) (-b)).quasiMeasurePreserving.tendsto_ae
        simpa [sub_eq_add_neg] using hm (ae_write_sq hH' p)
      filter_upwards [hsq] with t ht hi
      change gap H (p::ps) t = _
      rw [gap_read H p ps hi.1 hi.2, show t-endTime H ps-3*(H:ℝ) = t-b by dsimp [b,a]; ring,
        ht, mul_one]
    have hreadBound : 2 * exp (-1) * (H:ℝ) ≤ ∫ t in b..c, 2 * exp (t-1) := by
      have hc := intervalIntegral.integral_mono_on hbc
        (show IntervalIntegrable (fun _ : ℝ => 2 * exp (-1)) volume b c from intervalIntegrable_const)
        (show IntervalIntegrable (fun t : ℝ => 2 * exp (t-1)) volume b c from
          (by fun_prop : Continuous _).intervalIntegrable ..) (fun t ht => by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply exp_le_exp.mpr
            linarith [ha, hab, ht.1])
      calc
        _ = ∫ _ in b..c, 2*exp (-1) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          dsimp [b, c]
          ring
        _ ≤ _ := hc
    rw [he]
    change _ ≤ ∫ t in (0:ℝ)..c, g t
    rw [← intervalIntegral.integral_add_adjacent_intervals (gap_int H (p::ps) 0 b)
        (gap_int H (p::ps) b c),
      ← intervalIntegral.integral_add_adjacent_intervals (gap_int H (p::ps) 0 a)
        (gap_int H (p::ps) a b), hold, hzero, hread]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    change _ ≤ (∫ t in (0:ℝ)..endTime H ps, gap H ps t) + 0 + _
    nlinarith [ih, hreadBound]

open Bilinear

/-- Each common read contributes at least its length times the smallest
terminal-time exponential weight on [0,1]. Guards and writes contribute zero. -/
theorem ideal_replay_gap {d : ℕ} (K : DelayKernel) (H : ℝ≥0) (hH : 0 < H)
    (ps : List (WriteSphere d)) (hT : (ps.length : ℝ) * (4 * (H : ℝ)) = 1) :
    2 * exp (-1) * gain K * ps.length * H ≤
      (Wave.ofRaw (programRaw (program H true ps))).ideal K H 1 -
      (Wave.ofRaw (programRaw (program H false ps))).ideal K H 1 := by
  have term (side : Bool) :
      (Wave.ofRaw (programRaw (program H side ps))).ideal K H 1 =
        gain K * ∫ t in (0 : ℝ)..1, weighted (program H side ps) H t := by
    rw [Wave.ideal, response_duhamel, mul_zero, zero_add, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    change exp (-1*(1-t)) *
      (gain K * signal (program H side ps) t * signal (program H side ps) (t-H)) =
      gain K * (exp (t-1) * (signal (program H side ps) t * signal (program H side ps) (t-H)))
    rw [show -(1:ℝ)*(1-t) = t-1 by ring]
    ring
  rw [term true, term false, ← mul_sub,
    ← intervalIntegral.integral_sub (weighted_int _ _ _ _) (weighted_int _ _ _ _)]
  have h := integral_gap H hH ps
  rw [show endTime H ps = 1 from hT] at h
  calc
    _ = gain K * (2 * exp (-1) * ps.length * H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (gain_pos K).le

end PredictiveMemory.Replay
