import PredictiveMemory.CubicScore
import PredictiveMemory.BExperimentBankGain

/-! Lower bounds for the actual signed score on rectangular sets of event
times. Descendant gates reuse the prepared parent marker and bridge times. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped NNReal BigOperators
namespace PredictiveMemory.CubicExperiment.ScoreDesign

variable {k S : ℕ}

/-- Geometric conditions inside the short write/read cores. The position
conditions are in physical units before dividing by the corresponding widths. -/
structure Core (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lane : ℝ) (x : ArmTimes k) : Prop where
  root : ∀ q, |position u (x q)-D.center l 0 q| ≤ D.width 0
  lane_close : ∀ q, |velocity u (x q)-lane| ≤ D.velocityWidth
  references : ∀ j : Fin k, position u (atLabel x (2*j.val)) + velocity u (atLabel x (2*j.val)) -
    velocity u (atLabel x (2*j.val+1)) = D.marker l j.val
  descendants : ∀ (q : Fin (2*k+1)) (j : Fin k), 2*(j.val+1) ≤ q.val →
    |position u (x q)-D.center l (j.val+1) q| ≤ D.width (j.val+1)

private theorem bell_lower {B : ℝ → ℝ} {b w z : ℝ} (hB : ∀ y, |y| ≤ 1 → b ≤ B y)
    (hw : 0 < w) (hz : |z| ≤ w) : b ≤ B (z/w) := by
  apply hB
  rw [abs_div,abs_of_pos hw,div_le_one hw]
  exact hz

/-- All factors in one actual label share the same lower bound, including
the velocity mark at every marker and bridge but excluding the terminal mark. -/
theorem Core.label_lower {D : ScoreDesign k S} {u : Input 1} {l : Fin S} {lane : ℝ} {x : ArmTimes k}
    (h : Core D u l lane x) {b c : ℝ} (hb : b ∈ Icc (0:ℝ) 1)
    (hc : c ∈ Icc (0:ℝ) 1) (hB : ∀ y, |y| ≤ 1 → b ≤ D.bell y)
    (hvel : c ≤ 2*(lane-D.velocityWidth)) (q : Fin (2*k+1)) :
    b^(k+2)*c ≤ D.label u l lane x q := by
  have hr := bell_lower hB (D.width_pos 0 (Nat.zero_le _)) (h.root q)
  have hv := bell_lower hB D.velocityWidth_pos (h.lane_close q)
  let gate (j : Fin k) : ℝ := if 2*(j.val+1) ≤ q.val then
    D.bell ((position u (x q)-(position u (atLabel x (2*j.val))+velocity u (atLabel x (2*j.val))-
      velocity u (atLabel x (2*j.val+1)))-(D.center l (j.val+1) q-D.marker l j.val))/D.width (j.val+1)) else 1
  have hg (j : Fin k) : b ≤ gate j := by
    unfold gate
    split_ifs with hj
    · rw [h.references j,show position u (x q)-D.marker l j.val-(D.center l (j.val+1) q-D.marker l j.val)
        = position u (x q)-D.center l (j.val+1) q by ring]
      exact bell_lower hB (D.width_pos _ j.isLt) (h.descendants q j hj)
    · exact hb.2
  have hp : b^k ≤ ∏ j, gate j := by
    simpa using Finset.prod_le_prod (s:=Finset.univ) (f:=fun _ : Fin k => b)
      (fun _ _ => hb.1) (fun i _ => hg i)
  have hm : c ≤ (if q.val < 2*k then 2*velocity u (x q) else 1) := by
    split_ifs
    · linarith [(abs_le.mp (h.lane_close q)).1]
    · exact hc.2
  change _ ≤ _ * _ * (∏ j, gate j) * _
  have hproduct := mul_le_mul
    (mul_le_mul (mul_le_mul hr hv hb.1 (hb.1.trans hr)) hp (pow_nonneg hb.1 k)
      (mul_nonneg (hb.1.trans hr) (hb.1.trans hv))) hm hc.1
      (mul_nonneg (mul_nonneg (hb.1.trans hr) (hb.1.trans hv)) ((pow_nonneg hb.1 k).trans hp))
  convert hproduct using 1
  ring

theorem Core.arm_lower {D : ScoreDesign k S} {u : Input 1} {l : Fin S} {lane : ℝ} {x : ArmTimes k}
    (h : Core D u l lane x) {b c E : ℝ} (hb : b ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1)
    (hB : ∀ y, |y| ≤ 1 → b ≤ D.bell y) (hvel : c ≤ 2*(lane-D.velocityWidth))
    (hE : E ≤ |D.span (atLabel x (2*k)-atLabel x 0)|) :
    E*(b^(k+2)*c)^(2*k+1) ≤ D.arm u l lane x := by
  have hp : (b^(k+2)*c)^(2*k+1) ≤ ∏ q, D.label u l lane x q := by
    simpa using Finset.prod_le_prod (s:=Finset.univ) (f:=fun _ : Fin (2*k+1) => b^(k+2)*c)
      (fun _ _ => mul_nonneg (pow_nonneg hb.1 _) hc.1) (fun q _ => h.label_lower hb hc hB hvel q)
  exact mul_le_mul hE hp (pow_nonneg (mul_nonneg (pow_nonneg hb.1 _) hc.1) _) (abs_nonneg _)

/-- Positive diagonal sample with the two genuine terminal marks already
combined. We can use a different prepared input and a different weight in each
of the two histories. -/
theorem matched_integrand_lower (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (t : ℝ) (x : Times k)
    {aw ar delay smooth mark : ℝ} (hw : 0 ≤ aw) (hr : 0 ≤ ar) (hd : 0 ≤ delay) (hs : 0 ≤ smooth) (hm : 0 ≤ mark)
    (hW : aw ≤ D.arm u l (4/100) x.1) (hR : ar ≤ D.arm u l (5/100) x.2)
    (hD : delay ≤ D.delay (atLabel x.2 0 - atLabel x.1 (2*k)))
    (hS : smooth ≤ D.smoothing (t-atLabel x.2 (2*k)))
    (hM : mark ≤ terminalMark u (atLabel x.1 (2*k))*terminalMark u (atLabel x.2 (2*k))) :
    aw*delay*ar*smooth*mark ≤ D.integrand u l t x := by
  unfold integrand kernelProduct
  rw [mul_assoc (_*_*_*_) _ _]
  exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hW hD hd (hw.trans hW)) hR hr
    (mul_nonneg (hw.trans hW) (hd.trans hD))) hS hs
    (mul_nonneg (mul_nonneg (hw.trans hW) (hd.trans hD)) (hr.trans hR))) hM hm
    (mul_nonneg (mul_nonneg (mul_nonneg (hw.trans hW) (hd.trans hD)) (hr.trans hR)) (hs.trans hS))

/-- Rectangular core sets have exactly the product of their widths as mass.
The two independent arms use separate event-time variables. -/
theorem box_volume (w₀ w₁ r₀ r₁ : ArmTimes k) (hw : w₀ ≤ w₁) (hr : r₀ ≤ r₁) :
    volume.real ((Icc w₀ w₁) ×ˢ (Icc r₀ r₁)) =
      (∏ i, (w₁ i-w₀ i))*(∏ i, (r₁ i-r₀ i)) := by
  change (volume.prod volume _).toReal = _
  rw [Measure.prod_prod,ENNReal.toReal_mul,Real.volume_Icc_pi_toReal hw,Real.volume_Icc_pi_toReal hr]

/-- Integrating an a.e. lower bound on the true score over a good box. -/
theorem matched_box_lower (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (t : ℝ≥0)
    (w₀ w₁ r₀ r₁ : ArmTimes k) (hw : w₀ ≤ w₁) (hr : r₀ ≤ r₁) (gain : ℝ)
    (hbox : Icc w₀ w₁ ×ˢ Icc r₀ r₁ ⊆ domain k t)
    (hgain : ∀ᵐ x ∂volume.restrict (Icc w₀ w₁ ×ˢ Icc r₀ r₁), gain ≤ D.integrand u l t x) :
    gain*(∏ i, (w₁ i-w₀ i))*(∏ i, (r₁ i-r₀ i)) ≤
      ∫ x in Icc w₀ w₁ ×ˢ Icc r₀ r₁, D.integrand u l t x := by
  let B := Icc w₀ w₁ ×ˢ Icc r₀ r₁
  have hfinite : volume B ≠ ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  have hlo := integral_mono_ae (integrableOn_const (μ:=volume) (s:=B) (C:=gain) hfinite)
    ((D.integrable_integrand u l t).mono_set hbox) hgain
  rw [setIntegral_const,smul_eq_mul,box_volume w₀ w₁ r₀ r₁ hw hr] at hlo
  linarith only [hlo]

end PredictiveMemory.CubicExperiment.ScoreDesign
