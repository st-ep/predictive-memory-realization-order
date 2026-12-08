import PredictiveMemory.BExperimentBankOff
import PredictiveMemory.CubicBankKernels

/-! Tail and mass constants for the one concrete family of packed experiments.
The normalized four-unit budget is independent of P, R, N and the input. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped BigOperators NNReal Topology ENNReal
namespace PredictiveMemory.CubicExperiment.Packing
open Calendar Calendar.Schedule ScoreDesign

def stripUnit (k : ℕ) (c : ℝ) := widthConstant k gateSpeed windowLength (SpatialBell.area c)

theorem stripUnit_nonneg (k : ℕ) (c : ℝ) : 0 ≤ stripUnit k c := by
  have B : 0 ≤ SpatialBell.area c := by
    unfold SpatialBell.area
    exact mul_nonneg (by positivity) (integral_nonneg fun x => by positivity)
  have hτ : 0 < windowLength := by norm_num [windowLength]
  have hd : 0 < 1-exp (-(1/((2*k+1:ℕ):ℝ))*windowLength) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hτ))
  unfold stripUnit widthConstant
  positivity [show 0 ≤ gateSpeed by norm_num [gateSpeed]]

theorem designAt_controls {a c : ℝ} (s : Scales a) (hc : 0 < c) (accuracy A : ℝ) {R : ℕ} (hR : 0 < R) :
    ∀ᶠ N : ℕ in atTop, ∀ (hn : 1 < (N:ℝ)) (hs : 0 < count (2/100) (margin N) (width s N) s.k),
      let D := designAt s (-1/100) (2/100) c accuracy R N hn hs
      TailKernels D (margin N) ((N:ℝ)^(-A)) ∧ OffBudget D (delayCenter N) (stripUnit s.k c * D.widthMass) := by
  have hβ : 1/2 ≤ s.β₀ := (le_max_right _ _).trans s.tails.1.le
  have hg : s.γ < 1 := s.span.2.2.1.trans s.span.2.2.2.2.2
  have hs := SpatialBell.scaled_tail (d:=1) hc hβ zero_lt_one A
  have hv := SpatialBell.lane_tail hc hβ s (band:=1/2000) (by norm_num) A
  have hv' := SpatialBell.lane_tail hc hβ s (band:=laneBand) (by norm_num [laneBand]) 2
  filter_upwards [hs,hv,hv',rate_eventually hR,span_tail_eventually s.span.1 hg (by norm_num : (0:ℝ)<1) A] with N hb hvel hvel' hrate hlong hn hS
  let D := designAt s (-1/100) (2/100) c accuracy R N hn hS
  have hp := zero_lt_one.trans hn
  have hN : 0 < N := by exact_mod_cast hp
  have hspan (z : ℝ) (hz : 0 ≤ z) : |D.span z| ≤ exp (-z) := abs_spanKernel_le (rpow_nonneg hp.le _) hz
  have bell (z : ℝ) : D.bell z ∈ Icc (0:ℝ) 1 := SpatialBell.range_value .. 
  have U : 0 ≤ D.widthMass := mul_nonneg (D.width_pos _ le_rfl).le (Finset.prod_nonneg fun _ _ => sq_nonneg _)
  refine ⟨⟨rpow_nonneg hp.le _,bell,?_,?_,?_,?_,fun z hz => delay_mem hN hz,?_⟩,⟨mul_nonneg (stripUnit_nonneg ..) U,?_,?_⟩⟩
  · intro z hz; exact hb z (by simpa using hz)
  · intro r z hz; exact hvel z (lane r) (by linarith)
  · intro z hz; exact (hspan z hz).trans (exp_le_one_iff.mpr (by linarith))
  · intro z hz
    apply (hlong z hz.le).trans
    exact mul_le_of_le_one_right (rpow_nonneg hp.le _) (exp_le_one_iff.mpr (by linarith))
  · intro z hz
    have H := smoothing_bounds hrate.2.1 hz (smoothingDegree accuracy R N)
    exact ⟨H.1,H.2.trans (exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hrate.1.le hz]))⟩
  · intro z hz
    change |delay N z| ≤ _
    rw [abs_of_nonneg (delay_mem hN hz).1]; exact delay_quartic hN hz
  · intro u l read b
    have τp : 0 < windowLength := by norm_num [windowLength]
    have tail := rpow_nonneg hp.le (-2)
    have d := D.armDensity_window u l bell (SpatialBell.integrable_value hc _ (pow_pos hN 3))
      (by norm_num [gateSpeed] : 0 < gateSpeed) tail τp (lane:=lane read) (band:=laneBand)
      (by cases read <;> norm_num [gateSpeed,laneBand,windowLength,lane])
      (fun z hh => hvel' z (lane read) hh) hspan b
    apply d.trans
    apply ENNReal.ofReal_le_ofReal
    apply D.armBudget_le_widthMass (by norm_num [gateSpeed]) τp tail (fun z => (bell z).1) (SpatialBell.integral_value hc _ (pow_pos hN 3))
    intro j hj
    exact (mul_le_of_le_one_left tail (by norm_num [windowLength] : windowLength ≤ 1)).trans (SpatialBell.width_lower s hn.le hj)

theorem designAt_outer {a : ℝ} (s : Scales a) (c accuracy : ℝ) (R : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (hn : 1 < (N:ℝ)) (hs : 0 < count (2/100) (margin N) (width s N) s.k),
      let D := designAt s (-1/100) (2/100) c accuracy R N hn hs
      OuterSettings D (margin N) (-1/100) (2/100) (4/100) ∧ OuterSettings D (margin N) (-1/100) (2/100) (5/100) := by
  have site (lane : ℝ) (hl : 1/100 < lane) : Icc (-1/100:ℝ) ((-1/100)+(2/100)) ⊆ Ioo (-lane) lane :=
    fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩
  filter_upwards [designAt_lanes s c accuracy R,
    outer_settings_eventually s (by norm_num : (0:ℝ)<4/100) (by norm_num) (site _ (by norm_num)),
    outer_settings_eventually s (by norm_num : (0:ℝ)<5/100) (by norm_num) (site _ (by norm_num))] with N h hw hr hn hs
  have hb := (h hn hs).1.geometry
  exact ⟨hw _ hb rfl rfl,hr _ hb rfl rfl⟩

end PredictiveMemory.CubicExperiment.Packing
