import PredictiveMemory.BExperimentCycle
import PredictiveMemory.CubicScore

/-! Executing prepared segments in a genuine history. Each address pole obeys
its restart law for the quotient input induced by a concatenation of programs. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped NNReal Topology
namespace PredictiveMemory.CubicExperiment
open Replay

private def programPole (l c : ℝ) (ss : List Segment) (t : ℝ) : ℝ :=
  Bilinear.response l 0 (fun q => c*signal ss q) t

private theorem physical_pole (l c : ℝ) (ss : List Segment) {t : ℝ} (ht : 0 ≤ t) :
    Bilinear.response l 0 (fun q => c*Bilinear.signal (programInput ss) q) t = programPole l c ss t := by
  let raw := programRaw ss
  have hr : (inputRep (inputOf raw)).val =ᵐ[volume.restrict (Ici 0)] raw.val :=
    Quotient.exact (Quotient.out_eq (inputOf raw))
  unfold programPole Bilinear.response
  congr 2
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp hr] with q hq hm
  rw [uIoc_of_le ht] at hm
  have eqn : Bilinear.signal (programInput ss) q = signal ss q :=
    congrArg (fun z : Control 1 => z.val 0) (hq hm.1.le)
  rw [eqn]

private theorem programPole_append (l c : ℝ) (ss vv : List Segment) {t : ℝ} (ht : 0 ≤ t) :
    programPole l c (ss++vv) (duration ss+t) =
      exp (-l*t)*programPole l c ss (duration ss) + programPole l c vv t := by
  let a : ℝ := duration ss
  let f := fun q : ℝ => exp (-l*(a+t-q)) * (c*signal (ss++vv) q)
  have int (b d) : IntervalIntegrable f volume b d := by
    have hs : IntervalIntegrable (signal (ss++vv)) volume b d :=
      (intervalIntegrable_const (c := (1:ℝ))).mono_fun' (measurable_signal _).aestronglyMeasurable
        (.of_forall fun q => by simpa [Real.norm_eq_abs] using bounded_signal (ss++vv) q)
    exact (hs.const_mul c).continuousOn_mul (by fun_prop)
  unfold programPole
  simp only [Bilinear.response_duhamel,mul_zero,zero_add]
  change (∫ q in (0:ℝ)..(a+t), f q) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (int 0 a) (int a (a+t))]
  congr 1
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne a] with q hq hm
    rw [uIoc_of_le (show 0 ≤ a from (duration ss).2)] at hm
    change exp (-l*(a+t-q)) * (c*signal (ss++vv) q) = _
    rw [signal_append_before ss vv q hm.1.le (lt_of_le_of_ne hm.2 hq),
      show -l*(a+t-q) = -l*t+(-l*(a-q)) by ring, exp_add]
    ring
  · calc
      _ = ∫ q in a..(a+t), exp (-l*(t-(q-a)))*(c*signal vv (q-a)) := by
        apply intervalIntegral.integral_congr
        intro q hq
        rw [uIcc_of_le (by linarith : a ≤ a+t)] at hq
        change exp (-l*(a+t-q)) * (c*signal (ss++vv) q) = _
        rw [signal_append_after _ _ _ hq.1,show a+t-q=t-(q-a) by ring]
      _ = _ := by
        exact (intervalIntegral.integral_comp_sub_right
          (fun q => exp (-l*(t-q))*(c*signal vv q)) a).trans (by simp)

private theorem first_program (s : List Segment) (z : ℝ) (hz : 0 ≤ z) :
    firstAddress (programInput s) z = programPole 1 (1/2) s z := by
  simpa only [firstAddress,div_eq_inv_mul,mul_one] using physical_pole 1 (1/2) s hz

private theorem second_program (s : List Segment) (z : ℝ) (hz : 0 ≤ z) :
    secondAddress (programInput s) z = programPole 2 1 s z := by
  simpa only [secondAddress,one_mul] using physical_pole 2 1 s hz

private theorem pole_prefix (l c : ℝ) (ss vv : List Segment) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (duration ss)) :
    programPole l c (ss++vv) t = programPole l c ss t := by
  unfold programPole Bilinear.response
  congr 2
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne (duration ss : ℝ)] with q hne hm
  rw [uIoc_of_le ht.1] at hm
  rw [signal_append_before _ _ _ hm.1.le (lt_of_le_of_ne (hm.2.trans ht.2) hne)]

theorem address_prefix (ss vv : List Segment) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (duration ss)) :
    position (programInput (ss++vv)) t = position (programInput ss) t ∧
    velocity (programInput (ss++vv)) t = velocity (programInput ss) t := by
  unfold position velocity
  rw [first_program (ss++vv) t ht.1,first_program ss t ht.1,
    second_program (ss++vv) t ht.1,second_program ss t ht.1,
    pole_prefix 1 (1/2) ss vv ht,pole_prefix 2 1 ss vv ht]
  exact ⟨rfl,rfl⟩

/-- An exact return of the two addresses in a genuine prefix permits the
next waveform to start from physical rest, at all times in its execution. -/
theorem address_restart (ss vv : List Segment) {t : ℝ} (ht : 0 ≤ t)
    (hpos : position (programInput ss) (duration ss) = 0)
    (hvel : velocity (programInput ss) (duration ss) = 0) :
    position (programInput (ss++vv)) (duration ss+t) = position (programInput vv) t ∧
      velocity (programInput (ss++vv)) (duration ss+t) = velocity (programInput vv) t := by
  have hh : 0 ≤ (duration ss : ℝ) := (duration ss).2
  unfold position velocity at *
  have hp₁ : programPole 1 (1/2) ss (duration ss) = 0 := by
    linarith only [first_program ss _ hh,second_program ss _ hh,hpos,hvel]
  have hp₂ : programPole 2 1 ss (duration ss) = 0 := by
    linarith only [first_program ss _ hh,second_program ss _ hh,hpos,hvel]
  rw [first_program (ss++vv) _ (add_nonneg hh ht),second_program (ss++vv) _ (add_nonneg hh ht),first_program vv _ ht,second_program vv _ ht,
    programPole_append 1 (1/2) ss vv ht,programPole_append 2 1 ss vv ht]
  rw [hp₁,hp₂]
  simp


/-- A segment occurring inside a genuine longer history realizes its complete
prescribed path, including the two boundaries and all partial observations. -/
theorem PreparedPath.executed (p : PreparedPath) (T : ℝ≥0) (ss vv : List Segment)
    (hs : position (programInput ss) (duration ss)=0) (hvs : velocity (programInput ss) (duration ss)=0)
    (hp : p.displacement 0=0) (hvp : p.speed 0=0)
    (hb : ∀ q ∈ Icc (0:ℝ) T, |p.drive q| ≤ 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    position (programInput ((ss++[p.segment T])++vv)) ((duration ss:ℝ)+t)=p.displacement t ∧
    velocity (programInput ((ss++[p.segment T])++vv)) ((duration ss:ℝ)+t)=p.speed t/2 := by
  have htime : (duration ss:ℝ)+t ∈ Icc (0:ℝ) (duration (ss++[p.segment T])) := by
    rw [duration_append, duration_cons, duration_nil, add_zero, NNReal.coe_add]
    exact ⟨add_nonneg (duration ss).2 ht.1,add_le_add_right ht.2 _⟩
  have HA := address_prefix (ss++[p.segment T]) vv htime
  have HB := address_restart ss [p.segment T] ht.1 hs hvs
  have HC := p.segment_realizes T hp hvp hb ht
  exact ⟨HA.1.trans (HB.1.trans HC.1), HA.2.trans (HB.2.trans HC.2)⟩

/-- The actual observable uses the same prescribed acceleration at a.e. time
in an executed segment, under arbitrary previous and subsequent bank choices. -/
theorem PreparedPath.executed_mark (p : PreparedPath) (T : ℝ≥0) (ss vv : List Segment)
    (hs : position (programInput ss) (duration ss)=0) (hvs : velocity (programInput ss) (duration ss)=0)
    (hp : p.displacement 0=0) (hvp : p.speed 0=0)
    (hb : ∀ q ∈ Icc (0:ℝ) T, |p.drive q| ≤ 1) :
    ∀ᵐ q, q ∈ Icc (duration ss:ℝ) ((duration ss:ℝ)+T) →
      ScoreDesign.terminalMark (programInput ((ss++[p.segment T])++vv)) q = p.acceleration (q-duration ss) := by
  let raw := programRaw ((ss++[p.segment T])++vv)
  have hr : (inputRep (inputOf raw)).val =ᵐ[volume.restrict (Ici 0)] raw.val :=
    Quotient.exact (Quotient.out_eq (inputOf raw))
  filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp hr, volume.ae_ne ((duration ss:ℝ)+T)] with q hrep hne hq
  have ht : q-(duration ss:ℝ) ∈ Icc (0:ℝ) T := ⟨sub_nonneg.mpr hq.1,by linarith [hq.2]⟩
  have hx := p.executed T ss vv hs hvs hp hvp hb ht
  rw [show (duration ss:ℝ)+(q-duration ss)=q by ring] at hx
  have hqt : q < (duration ss:ℝ)+T := lt_of_le_of_ne hq.2 hne
  have eqsig : Bilinear.signal (programInput ((ss++[p.segment T])++vv)) q = p.drive (q-duration ss) := by
    change ((inputRep (inputOf raw)).val q).val 0 = _
    rw [hrep ((duration ss).2.trans hq.1)]
    change signal ((ss++[p.segment T])++vv) q = _
    have hd : (duration (ss++[p.segment T]):ℝ) = (duration ss:ℝ)+T := by
      rw [duration_append,duration_cons,duration_nil,add_zero,NNReal.coe_add]; rfl
    rw [signal_append_before _ _ _ ((duration ss).2.trans hq.1) (hd.symm ▸ hqt),
      signal_append_after _ _ _ hq.1]
    change (if q-(duration ss:ℝ) < (T:ℝ) then max (-1) (min 1 (p.drive (q-duration ss))) else 0) = _
    have hm := abs_le.mp (hb _ ht)
    rw [if_pos (by linarith),min_eq_right hm.2,max_eq_right hm.1]
  rw [ScoreDesign.terminalMark,eqsig,hx.1,hx.2,PreparedPath.drive]
  ring

end PredictiveMemory.CubicExperiment
