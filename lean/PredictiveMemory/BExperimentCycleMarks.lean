import PredictiveMemory.BExperimentCyclePulses
import PredictiveMemory.CubicScore

/-! Signed terminal payloads sampled by the actual score. The control
representative can disagree at switches, so these identities hold a.e. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped NNReal Topology
namespace PredictiveMemory.CubicExperiment.PreparedPath

theorem integral_speed (p : PreparedPath) (a b : ℝ) :
    (∫ t in a..b, p.speed t) = p.displacement b - p.displacement a := by
  rw [← (p.displacement_ac a b).integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  exact p.displacement_deriv.mono fun _ hd _ => hd.deriv.symm

theorem integral_acceleration (p : PreparedPath) (a b : ℝ) :
    (∫ t in a..b, p.acceleration t) = p.speed b - p.speed a := by
  rw [← (p.speed_ac a b).integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  exact p.speed_deriv.mono fun _ hd _ => hd.deriv.symm

/-- The terminal mark in each arm of the score reads the prescribed
acceleration throughout the bounded segment, up to a null set of times. -/
theorem terminalMark_segment (p : PreparedPath) (T : ℝ≥0)
    (h₀ : p.displacement 0 = 0) (hv₀ : p.speed 0 = 0)
    (hb : ∀ t ∈ Icc (0:ℝ) T, |p.drive t| ≤ 1) :
    ∀ᵐ t, t ∈ Icc (0:ℝ) T →
      ScoreDesign.terminalMark (Replay.programInput [p.segment T]) t = p.acceleration t := by
  let raw := Replay.programRaw [p.segment T]
  have hr : (inputRep (inputOf raw)).val =ᵐ[volume.restrict (Ici 0)] raw.val :=
    Quotient.exact (Quotient.out_eq (inputOf raw))
  filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp hr,volume.ae_ne (T:ℝ)] with t he hne ht
  have hs : Bilinear.signal (Replay.programInput [p.segment T]) t = p.drive t := by
    change ((inputRep (inputOf raw)).val t).val 0 = _
    rw [he ht.1]
    change (if t < (T:ℝ) then max (-1) (min 1 (p.drive t)) else 0) = _
    have h := abs_le.mp (hb t ht)
    rw [if_pos (lt_of_le_of_ne ht.2 hne),min_eq_right h.2,max_eq_right h.1]
  obtain ⟨hx,hv⟩ := p.segment_realizes T h₀ hv₀ hb ht
  rw [ScoreDesign.terminalMark,hs,hx,hv,drive]
  ring

/-- A signed payload inserted in a nominal cycle has the desired terminal
mark whenever the nominal acceleration vanishes on the payload interval. -/
theorem terminalMark_payload (base : PreparedPath) (a h d V : ℝ) (T : ℝ≥0)
    (hh : 0 < h) (hd : h ≤ d) (hbase : ∀ t ∈ Ioc a (a+h), base.acceleration t = 0)
    (h₀ : (add base (scale V (leafPulse a h d))).displacement 0 = 0)
    (hv₀ : (add base (scale V (leafPulse a h d))).speed 0 = 0)
    (hb : ∀ t ∈ Icc (0:ℝ) T, |(add base (scale V (leafPulse a h d))).drive t| ≤ 1) :
    ∀ᵐ t, t ∈ Icc (0:ℝ) T → t ∈ Ioc a (a+h) →
      ScoreDesign.terminalMark (Replay.programInput [(add base (scale V (leafPulse a h d))).segment T]) t = V := by
  filter_upwards [terminalMark_segment _ T h₀ hv₀ hb] with t he ht hc
  rw [he ht]
  change base.acceleration t + V * (leafPulse a h d).acceleration t = V
  rw [hbase _ hc,leafPulse_payload hh hd hc]
  ring

end PredictiveMemory.CubicExperiment.PreparedPath
