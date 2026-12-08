import PredictiveMemory.CubicWindowMass

/-! Uniform mass of one arm on a terminal time window. Distributing the
span exponential over all labels allows the start to range over the entire
past, including holds and repeated returns. -/
noncomputable section
open MeasureTheory Set Real
open scoped BigOperators
namespace PredictiveMemory.CubicExperiment.ScoreDesign

variable {k S : ℕ}
private abbrev Index (k : ℕ) := Fin (2*k+1)

def backwardWeight (rate h t : ℝ) : ℝ := exp (-rate * max (h-t) 0)

private theorem weight_le_one {rate : ℝ} (hr : 0 ≤ rate) (h t : ℝ) :
    backwardWeight rate h t ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (le_max_right ..))

def widthBudget (D : ScoreDesign k S) (i : Index k) (c τ tail : ℝ) : ℝ :=
  D.width (i.val/2)/c * (∫ z, D.bell z) + τ*tail

/-- Product of discounted genuine label gates over the whole input history. -/
theorem discounted_labels (D : ScoreDesign k S) (u : Input 1) (l : Fin S)
    {lane c band tail τ h rate : ℝ} (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1)
    (hI : Integrable D.bell) (hc : 0 < c) (htail : 0 ≤ tail) (hτ : 0 < τ)
    (hh : 0 ≤ h) (hr : 0 < rate) (hw : c ≤ 2*(lane-band-2*τ))
    (hoff : ∀ z, band < |z-lane| → D.bell ((z-lane)/D.velocityWidth) ≤ tail) :
    (∫ x in pi univ (fun _ : Index k => Ioc 0 h),
      ∏ i, backwardWeight rate h (x i)*D.lastGate u l lane i x) ≤
      ∏ i : Index k, D.widthBudget i c τ tail/(1-exp (-rate*τ)) := by
  let g := fun (i : Index k) (x : ArmTimes k) => backwardWeight rate h (x i) * D.lastGate u l lane i x
  have wcont : Continuous (backwardWeight rate h) := by unfold backwardWeight; fun_prop
  have wp (i : Index k) : 0 ≤ D.widthBudget i c τ tail := add_nonneg
    (mul_nonneg (div_nonneg (D.width_pos _ (level_le i)).le hc.le) (integral_nonneg fun z => (hB z).1))
    (mul_nonneg hτ.le htail)
  have m (i : Index k) (x : ArmTimes k) : (∫ t in Ioc (0:ℝ) h, g i (Function.update x i t)) ≤
      D.widthBudget i c τ tail/(1-exp (-rate*τ)) := by
    let f := fun t => D.bell ((position u t - D.lastCenter u l i x)/D.width (i.val/2)) *
      D.bell ((velocity u t - lane)/D.velocityWidth)
    have hp : Continuous (position u) := continuous_iff_continuousAt.mpr (fun t => (position_hasDerivAt u t).continuousAt)
    have hv := velocity_continuous u
    have hb := D.bell_cont
    have hf : Continuous f := by unfold f; fun_prop
    have hg (t) : D.lastGate u l lane i (Function.update x i t) = f t := by
      have hcent := D.lastCenter_past u l i (Function.update x i t) x (fun j hj => Function.update_of_ne hj.ne _ _)
      simp only [lastGate,Function.update_self,hcent,f]
    rw [← intervalIntegral.integral_of_le hh]
    calc _ = ∫ t in (0:ℝ)..h, exp (-rate*(h-t))*f t := by
           apply intervalIntegral.integral_congr
           intro t ht
           rw [uIcc_of_le hh] at ht
           simp only [g,hg,Function.update_self,backwardWeight,max_eq_left (sub_nonneg.mpr ht.2)]
         _ ≤ _ := by
           apply discounted_window_mass hf (fun t => mul_nonneg (hB _).1 (hB _).1) hτ hr (wp i) _ hh
           intro a b ha hab hba
           have localMass := D.lastGate_mass u l i x hB hI ha hab hc htail (by linarith) hoff
           rw [← intervalIntegral.integral_of_le hab] at localMass
           simp only [hg] at localMass
           exact localMass.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hba htail))
  change (∫ x, ∏ i, g i x ∂(Measure.pi (fun _ : Index k => (volume : Measure ℝ))).restrict _) ≤ _
  rw [Measure.restrict_pi_pi]
  apply label_product_integral_le
  · intro i
    exact ((wcont.measurable.comp (measurable_pi_apply i)).mul (D.lastGate_meas u l lane i))
  · intro i x
    have hb := D.lastGate_range u l lane hB i x
    exact ⟨mul_nonneg (exp_pos _).le hb.1,mul_le_one₀ (weight_le_one hr.le _ _) hb.1 hb.2⟩
  · intro i x y he
    dsimp only [g]
    rw [he i le_rfl,D.lastGate_prefix u l lane i x y he]
  · exact m
  · intro i
    exact div_nonneg (wp i) (sub_nonneg.mpr (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) hτ.le)))

/-- All labels lie between the arm start and end, and its end is
in the terminal strip of width τ. -/
def armWindow (k : ℕ) (h τ : ℝ) : Set (ArmTimes k) :=
  {x | 0 ≤ atLabel x 0 ∧ h-τ ≤ atLabel x (2*k) ∧ atLabel x (2*k) ≤ h ∧
    ∀ i, atLabel x 0 ≤ x i ∧ x i ≤ atLabel x (2*k)}

private theorem armWindow_meas (h τ : ℝ) : MeasurableSet (armWindow k h τ) := by
  unfold armWindow atLabel
  simp only [setOf_and,setOf_forall]
  measurability

/-- One span decay covers a discount of rate 1/(2k+1) at every
label, at the price exp τ for the width of the observation window. -/
theorem span_le_discount {x : ArmTimes k} {h τ : ℝ} (hx : x ∈ armWindow k h τ) :
    exp (-(atLabel x (2*k)-atLabel x 0)) ≤ exp τ *
      ∏ i, backwardWeight (1/(2*k+1:ℕ)) h (x i) := by
  let R := atLabel x 0
  let t := atLabel x (2*k)
  have hp : 0 < ((2*k+1:ℕ):ℝ) := by positivity
  have bound (i : Index k) : -(1/((2*k+1:ℕ):ℝ))*(h-R) ≤
      -(1/((2*k+1:ℕ):ℝ))*max (h-x i) 0 := by
    rw [max_eq_left (sub_nonneg.mpr ((hx.2.2.2 i).2.trans hx.2.2.1))]
    apply mul_le_mul_of_nonpos_left (sub_le_sub_left (hx.2.2.2 i).1 h) (neg_nonpos.mpr (by positivity))
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hid : ((2*k+1:ℕ):ℝ)*(-(1/((2*k+1:ℕ):ℝ))*(h-R)) = -(h-R) := by field_simp
  rw [hid] at hsum
  simp only [backwardWeight,← Real.exp_sum,← exp_add,exp_le_exp]
  linarith [hx.2.1]

/-- Time-homogeneous mass bound for one actual score arm.
Every nonterminal uses the physical velocity and the terminal uses the
measurable acceleration mark. -/
theorem arm_window_mass (D : ScoreDesign k S) (u : Input 1) (l : Fin S)
    {lane c band tail τ h : ℝ} (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1)
    (hI : Integrable D.bell) (hc : 0 < c) (htail : 0 ≤ tail) (hτ : 0 < τ)
    (hh : 0 ≤ h) (hw : c ≤ 2*(lane-band-2*τ))
    (hoff : ∀ z, band < |z-lane| → D.bell ((z-lane)/D.velocityWidth) ≤ tail)
    (hspan : ∀ t : ℝ, 0 ≤ t → |D.span t| ≤ exp (-t)) :
    (∫ x in armWindow k h τ, |D.arm u l lane x * terminalMark u (atLabel x (2*k))|) ≤
      (10 * 2^(2*k+1) * exp τ) *
        ∏ i : Index k, D.widthBudget i c τ tail /
          (1-exp (-(1/((2*k+1:ℕ):ℝ))*τ)) := by
  let rate : ℝ := 1/(2*k+1:ℕ)
  have hr : 0 < rate := by dsimp [rate]; positivity
  let C : ℝ := 10*2^(2*k+1)*exp τ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let W := fun (x : ArmTimes k) => ∏ i, backwardWeight rate h (x i)*D.lastGate u l lane i x
  let A := armWindow k h τ
  let B : Set (ArmTimes k) := Icc 0 (fun _ => h)
  have hAB : A ⊆ B := by
    intro x hx
    exact ⟨fun i => hx.1.trans (hx.2.2.2 i).1, fun i => (hx.2.2.2 i).2.trans hx.2.2.1⟩
  have hW0 (x) : 0 ≤ W x := Finset.prod_nonneg (fun i _ =>
    mul_nonneg (exp_pos _).le (D.lastGate_range u l lane hB i x).1)
  have hW1 (x) : W x ≤ 1 := Finset.prod_le_one
    (fun i _ => mul_nonneg (exp_pos _).le (D.lastGate_range u l lane hB i x).1)
    (fun i _ => mul_le_one₀ (weight_le_one hr.le _ _)
      (D.lastGate_range u l lane hB i x).1 (D.lastGate_range u l lane hB i x).2)
  have mW : Measurable W := Finset.measurable_prod _ fun i _ =>
    (show Measurable (fun x : ArmTimes k => backwardWeight rate h (x i)) by
      unfold backwardWeight; fun_prop).mul (D.lastGate_meas u l lane i)
  have iW : IntegrableOn W B := by
    apply Integrable.mono' (integrableOn_const (C := (1:ℝ)) isCompact_Icc.measure_ne_top) mW.aestronglyMeasurable
    filter_upwards [] with x
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hW0 x)] using hW1 x
  have point (x : ArmTimes k) (hx : x ∈ A) :
      |D.arm u l lane x * terminalMark u (atLabel x (2*k))| ≤ C*W x := by
    let R := atLabel x 0
    let t := atLabel x (2*k)
    have hR : R ≤ t := (hx.2.2.2 0).1.trans (hx.2.2.2 0).2
    have hE := (hspan _ (sub_nonneg.mpr hR)).trans (span_le_discount hx)
    have hP : |∏ i, D.label u l lane x i| ≤ (2:ℝ)^(2*k+1)*∏ i, D.lastGate u l lane i x := by
      rw [Finset.abs_prod]
      calc _ ≤ ∏ i, 2*D.lastGate u l lane i x := Finset.prod_le_prod (fun _ _ => abs_nonneg _)
             (fun i _ => D.abs_label_le_lastGate u l lane i x ((hAB hx).1 i) hB)
           _ = _ := by simp [Finset.prod_mul_distrib]
    have hT := abs_mark u t (hx.1.trans hR)
    rw [arm,abs_mul,abs_mul,abs_abs]
    apply (mul_le_mul (mul_le_mul hE hP (abs_nonneg _) ((abs_nonneg _).trans hE))
      hT (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hE) ((abs_nonneg _).trans hP))).trans_eq
    simp only [W,Finset.prod_mul_distrib,C,rate]
    ring
  have mf : Measurable (fun x : ArmTimes k => |D.arm u l lane x * terminalMark u (atLabel x (2*k))|) := by
    have he := D.span_cont
    have hl : ∀ i, Measurable (fun x => D.label u l lane x i) := fun i => (D.cont_label u l lane i).measurable
    have hm := measurable_mark u
    unfold arm atLabel
    fun_prop
  have ia : IntegrableOn (fun x => |D.arm u l lane x * terminalMark u (atLabel x (2*k))|) A := by
    apply Integrable.mono' ((iW.mono_set hAB).const_mul C) mf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (armWindow_meas h τ)] with x hx
    simpa only [Real.norm_eq_abs,abs_abs] using point x hx
  calc
    _ ≤ ∫ x in A, C*W x := setIntegral_mono_on ia ((iW.mono_set hAB).const_mul C) (armWindow_meas h τ) point
    _ ≤ ∫ x in B, C*W x := setIntegral_mono_set (iW.const_mul C)
        (.of_forall fun x => mul_nonneg hC (hW0 x)) (Filter.Eventually.of_forall hAB)
    _ ≤ _ := by
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ hC
      have he : (pi univ fun _ : Index k => Ioc (0:ℝ) h) =ᵐ[(volume : Measure (ArmTimes k))] B :=
        Measure.univ_pi_Ioc_ae_eq_Icc
      rw [← setIntegral_congr_set (f := W) he]
      exact D.discounted_labels u l hB hI hc htail hτ hh hr hw hoff

end PredictiveMemory.CubicExperiment.ScoreDesign
