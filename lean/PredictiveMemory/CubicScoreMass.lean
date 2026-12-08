import PredictiveMemory.CubicDelayMass

/-! Uniform absolute mass on a terminal read window for the two arms of
the score. The delay acts on the write arm with a center set by the read
start. The two sets of label times remain independent before ordering. -/
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal BigOperators
namespace PredictiveMemory.CubicExperiment.ScoreDesign
variable {k S : ℕ}

def armEvents (k : ℕ) : Set (ArmTimes k) :=
  {x | 0 ≤ atLabel x 0 ∧ ∀ i, atLabel x 0 ≤ x i ∧ x i ≤ atLabel x (2*k)}

private theorem events_meas (k : ℕ) : MeasurableSet (armEvents k) := by
  unfold armEvents atLabel
  simp only [setOf_and,setOf_forall]
  measurability

def armDensity (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lane : ℝ) : ArmTimes k → ℝ≥0∞ :=
  (armEvents k).indicator (fun x => ENNReal.ofReal |D.arm u l lane x * terminalMark u (atLabel x (2*k))|)

theorem armDensity_meas (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lane : ℝ) :
    Measurable (D.armDensity u l lane) := by
  apply Measurable.indicator _ (events_meas k)
  have hl (i) := (D.cont_label u l lane i).measurable
  have hs := D.span_cont
  have hm := measurable_mark u
  unfold arm atLabel
  fun_prop

def armBudget (D : ScoreDesign k S) (c τ tail : ℝ) : ℝ :=
  (10 * 2^(2*k+1) * exp τ) * ∏ i : Fin (2*k+1), D.widthBudget i c τ tail /
    (1-exp (-(1/((2*k+1:ℕ):ℝ))*τ))

/-- The uniform arm-window estimate as a bound on the measurable terminal
time distribution. It holds for windows crossing zero and in the remote past. -/
theorem armDensity_window (D : ScoreDesign k S) (u : Input 1) (l : Fin S)
    {lane c band tail τ : ℝ} (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1)
    (hI : Integrable D.bell) (hc : 0 < c) (htail : 0 ≤ tail) (hτ : 0 < τ)
    (hw : c ≤ 2*(lane-band-2*τ))
    (hoff : ∀ z, band < |z-lane| → D.bell ((z-lane)/D.velocityWidth) ≤ tail)
    (hspan : ∀ t : ℝ, 0 ≤ t → |D.span t| ≤ exp (-t)) (b : ℝ) :
    (∫⁻ x in (fun x : ArmTimes k => atLabel x (2*k)) ⁻¹' Icc (b-τ) b,
      D.armDensity u l lane x) ≤ ENNReal.ofReal (D.armBudget c τ tail) := by
  let A := armWindow k b τ
  let v := fun x : ArmTimes k => |D.arm u l lane x * terminalMark u (atLabel x (2*k))|
  have heq : armEvents k ∩ ((fun x : ArmTimes k => atLabel x (2*k)) ⁻¹' Icc (b-τ) b) = A := by
    ext x
    change ((0 ≤ _ ∧ _) ∧ _ ≤ _ ∧ _ ≤ _) ↔ 0 ≤ _ ∧ _ ≤ _ ∧ _ ≤ _ ∧ _
    tauto
  rw [armDensity,lintegral_indicator (events_meas k),Measure.restrict_restrict (events_meas k),heq]
  by_cases hb : 0 ≤ b
  · let box : Set (ArmTimes k) := Icc 0 (fun _ => b)
    have sub : A ⊆ box := fun _ hx =>
      ⟨fun i => hx.1.trans (hx.2.2.2 i).1,fun i => (hx.2.2.2 i).2.trans hx.2.2.1⟩
    have cs : Continuous (D.arm u l lane) := by
      have hs := D.span_cont
      unfold arm atLabel
      exact ((hs.comp (by fun_prop)).abs).mul (continuous_finset_prod _ (fun i _ => D.cont_label u l lane i))
    have hm := measurable_mark u
    have mv : Measurable v := by unfold v atLabel; fun_prop
    obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact box).bddAbove_image cs.abs.continuousOn
    have iv : IntegrableOn v A := by
      apply Integrable.mono' (integrableOn_const (C:=M*10) ((measure_mono sub).trans_lt isCompact_Icc.measure_lt_top).ne) mv.aestronglyMeasurable
      have mA : MeasurableSet A := by
        rw [← heq]
        exact (events_meas k).inter ((measurable_pi_apply _) measurableSet_Icc)
      filter_upwards [ae_restrict_mem (μ:=volume) mA] with x hx
      have hM' := hM (mem_image_of_mem _ (sub hx))
      have hh := abs_mark u (atLabel x (2*k)) ((sub hx).1 _)
      simpa only [Real.norm_eq_abs,v,abs_abs,abs_mul] using mul_le_mul hM' hh
        (abs_nonneg _) ((abs_nonneg _).trans hM')
    rw [← ofReal_integral_eq_lintegral_ofReal iv (.of_forall fun x => abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (D.arm_window_mass u l hB hI hc htail hτ hb hw hoff hspan)
  · have hempty : A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hb (hx.1.trans ((hx.2.2.2 0).1.trans ((hx.2.2.2 0).2.trans hx.2.2.1)))
    simp [hempty]

def pairDensity (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (x : Times k) : ℝ≥0∞ :=
  if atLabel x.1 (2*k) ≤ atLabel x.2 0 then
    ENNReal.ofReal |D.delay (atLabel x.2 0-atLabel x.1 (2*k))| *
      D.armDensity u l (4/100) x.1 * D.armDensity u l (5/100) x.2
  else 0

theorem pairDensity_meas (D : ScoreDesign k S) (u : Input 1) (l : Fin S) :
    Measurable (D.pairDensity u l) := by
  have hd := D.delay_cont
  have hw := D.armDensity_meas u l (4/100)
  have hr := D.armDensity_meas u l (5/100)
  unfold pairDensity atLabel
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const

/-- Uniform absolute joint score mass at a read window. The two arm budgets
multiply and only one integral of the translated delay envelope is paid. -/
theorem pairDensity_window (D : ScoreDesign k S) (u : Input 1) (l : Fin S)
    {H τ K : ℝ} {W R : ℝ≥0∞} (hτ : 0 < τ) (hK : 0 ≤ K)
    (hd : ∀ q : ℝ, 0 ≤ q → |D.delay q| ≤ K * (1/(1+|q-H|)^4))
    (hw : ∀ b : ℝ, (∫⁻ x in (fun x : ArmTimes k => atLabel x (2*k)) ⁻¹' Icc (b-τ) b,
      D.armDensity u l (4/100) x) ≤ W)
    (hr : ∀ b : ℝ, (∫⁻ x in (fun x : ArmTimes k => atLabel x (2*k)) ⁻¹' Icc (b-τ) b,
      D.armDensity u l (5/100) x) ≤ R) (b : ℝ) :
    (∫⁻ x in (fun x : Times k => atLabel x.2 (2*k)) ⁻¹' Icc (b-τ) b,
      D.pairDensity u l x) ≤ (ENNReal.ofReal K * ENNReal.ofReal (delayWindowCost τ)*W)*R := by
  let I := (fun x : ArmTimes k => atLabel x (2*k)) ⁻¹' Icc (b-τ) b
  have hI : MeasurableSet I := (measurable_pi_apply _) measurableSet_Icc
  let B := ENNReal.ofReal K * ENNReal.ofReal (delayWindowCost τ)*W
  have inner (r : ArmTimes k) :
      (∫⁻ w : ArmTimes k, D.pairDensity u l (w,r)) ≤ B * D.armDensity u l (5/100) r := by
    let z := atLabel r 0 - H
    let f := fun w : ArmTimes k => ENNReal.ofReal (1/(1+|atLabel w (2*k)-z|)^4)* D.armDensity u l (4/100) w
    have hf := delay_window_mass (volume : Measure (ArmTimes k)) (fun x => atLabel x (2*k))
      (measurable_pi_apply _) _ τ hτ z W hw
    calc _ ≤ ∫⁻ w : ArmTimes k, (ENNReal.ofReal K*f w)*D.armDensity u l (5/100) r := by
           apply lintegral_mono
           intro w
           simp only [pairDensity]
           split_ifs with ok
           · apply mul_le_mul' _ le_rfl
             dsimp only [f]
             rw [← mul_assoc]
             apply mul_le_mul' _ le_rfl
             have e : |atLabel r 0 - atLabel w (2*k) - H| = |atLabel w (2*k)-z| := by
               rw [← abs_neg (atLabel w (2*k)-z)]
               congr 1; dsimp [z]; ring
             rw [← ENNReal.ofReal_mul hK,← e]
             exact ENNReal.ofReal_le_ofReal (hd _ (sub_nonneg.mpr ok))
           · exact zero_le _
         _ ≤ _ := by
           rw [lintegral_mul_const' _ _ (by
             by_cases e : r ∈ armEvents k
             · simpa only [armDensity,indicator_of_mem e] using (ENNReal.ofReal_ne_top (r:=|D.arm u l (5/100) r * terminalMark u (atLabel r (2*k))|))
             · simp only [armDensity,indicator_of_notMem e,ne_eq,ENNReal.zero_ne_top,not_false_eq_true]),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
           dsimp only [B]
           rw [mul_assoc (ENNReal.ofReal K) (ENNReal.ofReal (delayWindowCost τ)) W]
           exact mul_le_mul' (mul_le_mul' le_rfl hf) le_rfl
  change (∫⁻ x in Prod.snd ⁻¹' I, D.pairDensity u l x ∂(volume : Measure (ArmTimes k)).prod volume) ≤ _
  rw [← lintegral_indicator (measurable_snd hI)]
  rw [lintegral_prod_symm' _ ((D.pairDensity_meas u l).indicator (measurable_snd hI))]
  calc _ ≤ ∫⁻ r, B*(I.indicator (D.armDensity u l (5/100)) r) := by
         apply lintegral_mono
         intro r
         by_cases hi : r ∈ I
         · simpa only [Set.indicator_of_mem,Set.mem_preimage,hi,if_true,Set.indicator_apply] using inner r
         · simp [hi]
       _ ≤ _ := by
         rw [lintegral_const_mul _ ((D.armDensity_meas u l _).indicator hI),lintegral_indicator hI]
         exact mul_le_mul' le_rfl (hr b)

end PredictiveMemory.CubicExperiment.ScoreDesign
