import PredictiveMemory.CubicScoreMass
import Mathlib.MeasureTheory.Integral.Prod

/-! The terminal read time is a genuine Lebesgue time variable. Removing
it from the product of label spaces identifies the score with a scalar
convolution, and transfers the joint absolute window bound to its rate. -/
noncomputable section
open MeasureTheory Set Real Filter
open scoped NNReal ENNReal BigOperators
namespace PredictiveMemory.CubicExperiment.ScoreDesign
variable {k S : ℕ}

abbrev RateTimes (k : ℕ) := ArmTimes k × (Fin (2*k) → ℝ)

def joinTimes (k : ℕ) : RateTimes k × ℝ ≃ᵐ Times k :=
  MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl (ArmTimes k)).prodCongr
    (MeasurableEquiv.prodComm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (2*k+1) => ℝ) (Fin.last (2*k))).symm))

theorem joinTimes_volume (k : ℕ) : MeasurePreserving (joinTimes k) volume volume := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (2*k+1) => ℝ) (Fin.last (2*k))
  have hE : MeasurePreserving E volume volume := volume_preserving_piFinSuccAbove .. 
  have swap : MeasurePreserving (MeasurableEquiv.prodComm : (Fin (2*k) → ℝ) × ℝ ≃ᵐ _) volume volume :=
    Measure.measurePreserving_swap
  exact ((MeasurePreserving.id (volume : Measure (ArmTimes k))).prod (hE.symm.comp swap)).comp
    volume_preserving_prodAssoc

theorem terminal_joinTimes (x : RateTimes k × ℝ) : atLabel ((joinTimes k x).2) (2*k) = x.2 := by
  have hidx : (⟨2*k%(2*k+1),Nat.mod_lt _ (by omega)⟩ : Fin (2*k+1)) = Fin.last (2*k) := by
    apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  change ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (2*k+1) => ℝ) (Fin.last (2*k))).symm
    (x.2,x.1.2)) _ = _
  rw [hidx]
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]

def pairEvents (k : ℕ) : Set (Times k) :=
  {x | x.1 ∈ armEvents k ∧ x.2 ∈ armEvents k ∧ atLabel x.1 (2*k) ≤ atLabel x.2 0}

private theorem pairEvents_meas (k : ℕ) : MeasurableSet (pairEvents k) := by
  unfold pairEvents armEvents atLabel
  simp only [setOf_and,setOf_forall]
  measurability

def pairValue (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (x : Times k) : ℝ :=
  D.arm u l (4/100) x.1 * D.delay (atLabel x.2 0 - atLabel x.1 (2*k)) *
  D.arm u l (5/100) x.2 * terminalMark u (atLabel x.1 (2*k)) * terminalMark u (atLabel x.2 (2*k))

def signedPair (D : ScoreDesign k S) (u : Input 1) (l : Fin S) : Times k → ℝ :=
  (pairEvents k).indicator (D.pairValue u l)

def leafRate (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (r : ℝ) : ℝ :=
  ∫ x : RateTimes k, D.signedPair u l (joinTimes k (x,r))

def rate (D : ScoreDesign k S) (u : Input 1) (r : ℝ) : ℝ := ∑ l, D.leafRate u l r

theorem signedPair_meas (D : ScoreDesign k S) (u : Input 1) (l : Fin S) : Measurable (D.signedPair u l) := by
  apply Measurable.indicator _ (pairEvents_meas k)
  have ha (lane) : Continuous (D.arm u l lane) := by
    have hs := D.span_cont
    unfold arm atLabel
    exact ((hs.comp (by fun_prop)).abs).mul (continuous_finset_prod _ (fun i _ => D.cont_label u l lane i))
  have hd := D.delay_cont
  have hm := measurable_mark u
  unfold pairValue atLabel; fun_prop

private theorem domain_iff_pair (x : Times k) (t : ℝ) :
    x ∈ domain k t ↔ x ∈ pairEvents k ∧ atLabel x.2 (2*k) ∈ Icc (0:ℝ) t := by
  constructor
  · rintro ⟨h0,hw,ht,hs⟩
    have ehr := h0.trans (((hs 0).1.1.trans (hs 0).1.2).trans hw)
    have et := ehr.trans ((hs 0).2.1.trans (hs 0).2.2)
    exact ⟨⟨⟨h0,fun i => (hs i).1⟩,⟨ehr,fun i => (hs i).2⟩,hw⟩,et,ht⟩
  · rintro ⟨⟨⟨h0,hw⟩,⟨_,hr⟩,h⟩,_,ht⟩
    exact ⟨h0,h,ht,fun i => ⟨hw i,hr i⟩⟩

private theorem indicator_pull (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (t : ℝ≥0) (x : RateTimes k × ℝ) :
    (domain k t).indicator (D.integrand u l t) (joinTimes k x) =
      (Icc (0:ℝ) t).indicator (fun r => D.smoothing (t-r)*D.signedPair u l (joinTimes k (x.1,r))) x.2 := by
  have eqt := terminal_joinTimes x
  rcases x with ⟨b,r⟩
  dsimp only at eqt
  by_cases h₁ : joinTimes k (b,r) ∈ pairEvents k <;> by_cases h₂ : r ∈ Icc (0:ℝ) t
  · have hd := (domain_iff_pair _ _).mpr ⟨h₁,eqt.symm ▸ h₂⟩
    simp only [Set.indicator_of_mem hd,Set.indicator_of_mem h₂,signedPair,Set.indicator_of_mem h₁,
      integrand,kernelProduct,pairValue,eqt]
    ring
  all_goals
    have hn : joinTimes k (b,r) ∉ domain k t := by simp only [domain_iff_pair,eqt,h₁,h₂,and_true,and_false,not_false_eq_true]
    simp [hn,h₁,h₂,signedPair]

/-- The rate in the manuscript's convolution formula, obtained by moving
the terminal variable outside the product integral. -/
theorem leafScore_eq (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (t : ℝ≥0) :
    (∫ x in domain k t, D.integrand u l t x) =
      ∫ r in (0:ℝ)..t, D.smoothing (t-r)*D.leafRate u l r := by
  let F := (domain k t).indicator (D.integrand u l t)
  have im : Integrable F := (integrable_indicator_iff (domain_closed k t).measurableSet).mpr
    (D.integrable_integrand u l t)
  have ip : Integrable (fun x => F (joinTimes k x)) :=
    ((joinTimes_volume k).integrable_comp_emb (joinTimes k).measurableEmbedding).mpr im
  rw [← integral_indicator (domain_closed k t).measurableSet,intervalIntegral.integral_of_le (μ := volume) (f := fun r : ℝ => D.smoothing ((t:ℝ)-r)*D.leafRate u l r) (show (0:ℝ) ≤ t from t.2),
    ← integral_Icc_eq_integral_Ioc,← integral_indicator measurableSet_Icc]
  change (∫ x, F x) = _
  rw [← (joinTimes_volume k).integral_comp' F]
  change (∫ x, F (joinTimes k x) ∂(volume : Measure (RateTimes k)).prod (volume : Measure ℝ)) = _
  rw [integral_prod_symm _ ip]
  apply integral_congr_ae
  filter_upwards [] with r
  by_cases hr : r ∈ Icc (0:ℝ) t
  · simp only [F,indicator_pull,Set.indicator_of_mem hr,integral_const_mul,leafRate]
  · simp [F,indicator_pull,hr]

private theorem leafRate_prod_ind {D : ScoreDesign k S} (u : Input 1) (l : Fin S) (t : ℝ≥0) :
    Integrable ((Icc (0:ℝ) t).indicator (fun r => D.smoothing (t-r)*D.leafRate u l r)) := by
  let F := (domain k t).indicator (D.integrand u l t)
  have im : Integrable F := (integrable_indicator_iff (domain_closed k t).measurableSet).mpr
    (D.integrable_integrand u l t)
  have ip : Integrable (fun x => F (joinTimes k x))
      ((volume : Measure (RateTimes k)).prod volume) :=
    ((joinTimes_volume k).integrable_comp_emb (joinTimes k).measurableEmbedding).mpr im
  apply ip.integral_prod_right.congr
  filter_upwards [] with r
  by_cases hr : r ∈ Icc (0:ℝ) t
  · simp only [F,indicator_pull,Set.indicator_of_mem hr,integral_const_mul,leafRate]
  · simp [F,indicator_pull,hr]

theorem leafRate_smoothed_int (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (t : ℝ≥0) :
    IntervalIntegrable (fun r : ℝ => D.smoothing ((t:ℝ)-r)*D.leafRate u l r) volume 0 t := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le (show (0:ℝ) ≤ t from t.2) enorm_ne_top).mpr
  exact (integrable_indicator_iff measurableSet_Icc).mp (leafRate_prod_ind u l t)

theorem leafRate_int (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (t : ℝ≥0) :
    IntervalIntegrable (D.leafRate u l) volume 0 t := by
  let D' : ScoreDesign k S := { D with smoothing := fun _ => 1, smoothing_cont := continuous_const }
  have h := D'.leafRate_smoothed_int u l t
  change IntervalIntegrable (fun r : ℝ => 1*D.leafRate u l r) volume 0 t at h
  simpa using h

theorem rate_meas (D : ScoreDesign k S) (u : Input 1) : Measurable (D.rate u) := by
  apply Finset.measurable_sum
  intro l _
  exact (((D.signedPair_meas u l).comp (joinTimes k).measurable).stronglyMeasurable.integral_prod_left').measurable

theorem score_eq_smoothed_rate (D : ScoreDesign k S) (u : Input 1) (t : ℝ≥0) :
    D.score u t = ∫ r in (0:ℝ)..t, D.smoothing ((t:ℝ)-r)*D.rate u r := by
  unfold score rate
  simp_rw [D.leafScore_eq,Finset.mul_sum]
  rw [intervalIntegral.integral_finset_sum (fun l _ => D.leafRate_smoothed_int u l t)]

theorem signedPair_density (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (x : Times k) :
    ENNReal.ofReal |D.signedPair u l x| = D.pairDensity u l x := by
  classical
  by_cases w : x.1 ∈ armEvents k <;> by_cases r : x.2 ∈ armEvents k <;>
    by_cases z : atLabel x.1 (2*k) ≤ atLabel x.2 0 <;>
    simp [signedPair,pairEvents,pairValue,pairDensity,armDensity,w,r,z,abs_mul]
  simp (disch := positivity) only [ENNReal.ofReal_mul]
  ring

/-- Fubini relates the true time rate to the same joint positive mass
used in the two-arm window estimate, without assuming any cancellation. -/
theorem leafRate_window_le (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (a b : ℝ) :
    (∫⁻ r in Icc a b, ENNReal.ofReal |D.leafRate u l r|) ≤
      ∫⁻ x in (fun x : Times k => atLabel x.2 (2*k)) ⁻¹' Icc a b, D.pairDensity u l x := by
  let G := fun p : Times k =>
    ((fun x : Times k => atLabel x.2 (2*k)) ⁻¹' Icc a b).indicator (D.pairDensity u l) p
  have hdom : MeasurableSet ((fun x : Times k => atLabel x.2 (2*k)) ⁻¹' Icc a b) :=
    ((measurable_pi_apply _).comp measurable_snd) measurableSet_Icc
  have mg : Measurable G := (D.pairDensity_meas u l).indicator hdom
  rw [← lintegral_indicator hdom,← lintegral_indicator measurableSet_Icc]
  change _ ≤ ∫⁻ p, G p
  rw [← (joinTimes_volume k).lintegral_comp mg]
  change _ ≤ ∫⁻ p, G (joinTimes k p) ∂(volume : Measure (RateTimes k)).prod volume
  rw [lintegral_prod_symm' (μ := (volume : Measure (RateTimes k))) (ν := (volume : Measure ℝ)) (fun x => G (joinTimes k x)) (mg.comp (joinTimes k).measurable)]
  apply lintegral_mono
  intro r
  change (Icc a b).indicator _ r ≤ ∫⁻ x : RateTimes k, G (joinTimes k (x,r))
  by_cases hr : r ∈ Icc a b
  · have eg (x : RateTimes k) : G (joinTimes k (x,r)) = D.pairDensity u l (joinTimes k (x,r)) :=
      Set.indicator_of_mem (by simpa only [Set.mem_preimage,terminal_joinTimes] using hr) _
    simp only [Set.indicator_of_mem hr,eg]
    have h := enorm_integral_le_lintegral_enorm (μ:=volume) (f := fun x : RateTimes k => D.signedPair u l (joinTimes k (x,r)))
    simpa only [leafRate,← ofReal_norm_eq_enorm,Real.norm_eq_abs,D.signedPair_density] using h
  · rw [Set.indicator_of_notMem hr]; exact zero_le _

end PredictiveMemory.CubicExperiment.ScoreDesign
