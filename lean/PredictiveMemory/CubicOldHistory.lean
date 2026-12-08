import PredictiveMemory.CubicLagEnvelope

/-! Suppression of all contributions with an old first write event. The
bound holds for any nonnegative observation time and any past duration. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped NNReal BigOperators
namespace PredictiveMemory.CubicExperiment.ScoreDesign
variable {k S : ℕ}

def crudeArm (k : ℕ) : ℝ := 2^(2*k+1)

theorem arm_crude (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lane : ℝ)
    (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1) (hspan : ∀ t : ℝ, 0 ≤ t → |D.span t| ≤ exp (-t))
    (x : ArmTimes k) (hx : x ∈ armEvents k) :
    |D.arm u l lane x| ≤ exp (-(atLabel x (2*k)-atLabel x 0))*crudeArm k := by
  rw [arm,abs_mul,abs_abs,Finset.abs_prod]
  have hr := (hx.2 0).1.trans (hx.2 0).2
  have hG (i) : |D.label u l lane x i| ≤ 2 := (D.abs_label_le_lastGate u l lane i x
    (hx.1.trans (hx.2 i).1) hB).trans (mul_le_of_le_one_right (by norm_num) (D.lastGate_range u l lane hB i x).2)
  apply mul_le_mul (hspan _ (sub_nonneg.mpr hr)) _
    (Finset.prod_nonneg fun i _ => abs_nonneg _) (exp_pos _).le
  simpa [crudeArm] using Finset.prod_le_prod (s := Finset.univ) (fun i _ => abs_nonneg (D.label u l lane x i)) (fun i _ => hG i)

/-- In an ordered tuple of events, the two span lengths and the delay
sum to the elapsed time from the first write marker to the read endpoint. -/
theorem pair_crude (D : ScoreDesign k S) (u : Input 1) (l : Fin S) {price : ℝ}
    (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1) (hspan : ∀ t : ℝ, 0 ≤ t → |D.span t| ≤ exp (-t))
    (hdelay : ∀ z : ℝ, 0 ≤ z → |D.delay z| ≤ exp (price-z))
    (x : Times k) (hx : x ∈ pairEvents k) :
    |D.signedPair u l x| ≤ 100*(crudeArm k)^2 * exp (price-(atLabel x.2 (2*k)-atLabel x.1 0)) := by
  rw [signedPair,Set.indicator_of_mem hx]
  obtain ⟨hw,hr,hpair⟩ := hx
  have wa := D.arm_crude u l (4/100) hB hspan x.1 hw
  have ra := D.arm_crude u l (5/100) hB hspan x.2 hr
  have delay := hdelay _ (sub_nonneg.mpr hpair)
  have wm := abs_mark u (atLabel x.1 (2*k)) (hw.1.trans ((hw.2 0).1.trans (hw.2 0).2))
  have rm := abs_mark u (atLabel x.2 (2*k)) (hr.1.trans ((hr.2 0).1.trans (hr.2 0).2))
  unfold pairValue
  simp only [abs_mul]
  have hp : 0 ≤ crudeArm k := by unfold crudeArm; positivity
  calc _ ≤ (exp (-(atLabel x.1 (2*k)-atLabel x.1 0))*crudeArm k) *
             exp (price-(atLabel x.2 0-atLabel x.1 (2*k))) *
             (exp (-(atLabel x.2 (2*k)-atLabel x.2 0))*crudeArm k)*10*10 := by gcongr
       _ = _ := by
         rw [show price-(atLabel x.2 (2*k)-atLabel x.1 0)=
           -(atLabel x.1 (2*k)-atLabel x.1 0)+(price-(atLabel x.2 0-atLabel x.1 (2*k)))+
           -(atLabel x.2 (2*k)-atLabel x.2 0) by ring,exp_add,exp_add]
         ring

def oldSlice (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (t L : ℝ) (p : RateTimes k) : ℝ :=
  if atLabel p.1 0 ≤ t-L then D.signedPair u l (joinTimes k (p,t)) else 0

/-- Uniform mass of the old region. The price in the delay envelope can
be proportional to H; choosing L a sufficiently large multiple of H
still gives exponential decay. -/
theorem old_mass (D : ScoreDesign k S) (u : Input 1) (l : Fin S) {t L price : ℝ} (ht : 0 ≤ t)
    (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1) (hspan : ∀ q : ℝ, 0 ≤ q → |D.span q| ≤ exp (-q))
    (hdelay : ∀ z : ℝ, 0 ≤ z → |D.delay z| ≤ exp (price-z)) :
    (∫ p : RateTimes k, |D.oldSlice u l t L p|) ≤
      (100*(crudeArm k)^2*(1/freeDecay k)^(4*k+1)) * exp (price-L/2) := by
  let C := 100*(crudeArm k)^2*exp (price-L/2)
  let W := freeWeight k (freeDecay k) t
  let B := freeBox k t
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hW (p : RateTimes k) : 0 ≤ W p := mul_nonneg
    (Finset.prod_nonneg fun i _ => (exp_pos _).le) (Finset.prod_nonneg fun i _ => (exp_pos _).le)
  have cW : Continuous W := by unfold W freeWeight laplaceWeight; fun_prop
  have hcomp : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have im : Integrable (B.indicator (fun x => C*W x)) := (integrable_indicator_iff hcomp.measurableSet).mpr
    ((continuous_const.mul cW).continuousOn.integrableOn_compact hcomp)
  have nn (p : RateTimes k) : 0 ≤ B.indicator (fun p => C*W p) p :=
    Set.indicator_nonneg (fun p _ => mul_nonneg hC (hW p)) _
  have point (p : RateTimes k) : |D.oldSlice u l t L p| ≤ B.indicator (fun p => C*W p) p := by
    by_cases old : atLabel p.1 0 ≤ t-L
    · rw [oldSlice,if_pos old]
      by_cases mem : joinTimes k (p,t) ∈ pairEvents k
      · obtain ⟨_,w,r⟩ := free_between p t mem
        rw [Set.indicator_of_mem (free_supported p t mem)]
        have h := D.pair_crude u l hB hspan hdelay _ mem
        simp only [terminal_joinTimes,join_write] at h
        have he := exponential_lag_split (L:=L) (by linarith : L ≤ t-atLabel p.1 0)
          (fun i => (w i).1) (fun i => (r i).1)
        apply h.trans
        rw [sub_eq_add_neg price,exp_add]
        apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (exp_pos _).le)
          (by positivity : 0 ≤ (100:ℝ)*(crudeArm k)^2)).trans_eq
        dsimp only [C,W]
        rw [show price-L/2=price+(-L/2) by ring,exp_add]; ring
      · simpa only [signedPair,Set.indicator_of_notMem mem,Pi.zero_apply,abs_zero] using nn p
    · simpa only [oldSlice,if_neg old,abs_zero] using nn p
  have meas : Measurable (D.oldSlice u l t L) := by
    unfold oldSlice atLabel
    apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const) _ measurable_const
    exact (D.signedPair_meas u l).comp ((joinTimes k).measurable.comp (measurable_id.prodMk measurable_const))
  have ii : Integrable (fun p => |D.oldSlice u l t L p|) := im.mono' ((continuous_abs.measurable.comp meas).aestronglyMeasurable)
    (.of_forall fun p => by simpa only [Real.norm_eq_abs,abs_abs] using point p)
  apply (integral_mono ii im point).trans
  rw [integral_indicator hcomp.measurableSet, integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (freeWeight_mass (k:=k) (c:=freeDecay k) (by unfold freeDecay; positivity) ht) hC).trans_eq
  dsimp [C]; ring

end PredictiveMemory.CubicExperiment.ScoreDesign
