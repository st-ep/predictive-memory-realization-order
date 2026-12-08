import PredictiveMemory.CubicRecentGates

/-! A simultaneous translation preserves all three time kernels. The two
terminal marks need the instantaneous common input only at their own
integration times. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped NNReal BigOperators
namespace PredictiveMemory.CubicExperiment.ScoreDesign
variable {k S : ℕ}

def markedChange (k : ℕ) (K X : ℝ) : ℝ :=
  10*3^(2*k+1)*gateChange k K X + 9*crudeArm k

def markedLabels (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lane : ℝ) (x : ArmTimes k) : ℝ :=
  (∏ i, D.label u l lane x i)*terminalMark u (atLabel x (2*k))

theorem abs_label_of_nonneg (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lane : ℝ)
    (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1) (x : ArmTimes k) (i) (ht : 0 ≤ x i) :
    |D.label u l lane x i| ≤ 2 :=
  (D.abs_label_le_lastGate u l lane i x ht hB).trans
    (mul_le_of_le_one_right (by norm_num) (D.lastGate_range u l lane hB i x).2)

theorem labelProd_bound (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lane : ℝ)
    (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1) (x : ArmTimes k) (ht : ∀ i, 0 ≤ x i) :
    |∏ i, D.label u l lane x i| ≤ crudeArm k := by
  rw [Finset.abs_prod]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,crudeArm] using
    Finset.prod_le_prod (s:=Finset.univ) (fun i _ => abs_nonneg (D.label u l lane x i))
      (fun i _ => D.abs_label_of_nonneg u l lane hB x i (ht i))

theorem markedLabels_bound (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lane : ℝ)
    (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1) (x : ArmTimes k) (ht : ∀ i, 0 ≤ x i) :
    |D.markedLabels u l lane x| ≤ crudeArm k*10 := by
  rw [markedLabels,abs_mul]
  exact mul_le_mul (D.labelProd_bound u l lane hB x ht) (abs_mark u _ (ht _))
    (abs_nonneg _) (by unfold crudeArm; positivity)

theorem markedLabels_change (D : ScoreDesign k S) (T : ℝ≥0) (a : Past 1 T) (v : Input 1) (l : Fin S)
    (lane : ℝ) (x : ArmTimes k) {m K X : ℝ} (hm : 0 ≤ m)
    (recent : ∀ i, m ≤ x i) (hK : 0 ≤ K) (hX : 1 ≤ X)
    (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1)
    (hl : ∀ p q : ℝ, |D.bell p-D.bell q| ≤ K*|p-q|)
    (width : ∀ j ≤ k, 1/D.width j ≤ X) (vwidth : 1/D.velocityWidth ≤ X)
    (mark : |terminalMark (concat T a v) (T+atLabel x (2*k))-terminalMark v (atLabel x (2*k))| ≤
        9*exp (-(atLabel x (2*k)))) :
    |D.markedLabels (concat T a v) l lane (shiftArm T x) - D.markedLabels v l lane x| ≤
      markedChange k K X * exp (-m) := by
  let w := concat T a v
  have pos (i) := hm.trans (recent i)
  have pos' (i) := add_nonneg T.2 (pos i)
  have ge : 0 ≤ gateChange k K X := by unfold gateChange; positivity
  have prod := prod_change Finset.univ _ _ (by norm_num : 0 ≤ (2:ℝ)) (mul_nonneg ge (exp_pos _).le)
    (fun i => D.abs_label_of_nonneg w l lane hB (shiftArm T x) i (pos' i))
    (fun i => D.abs_label_of_nonneg v l lane hB x i (pos i))
    (fun i => D.label_change T a v l lane i x hm recent hK hX hB hl width vwidth)
  simp only [Finset.card_univ,Fintype.card_fin] at prod
  have hmark := mark.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (neg_le_neg (recent _))) (by norm_num))
  unfold markedLabels
  apply (mul_change ..).trans
  apply (add_le_add (mul_le_mul prod (abs_mark w _ (pos' _)) (abs_nonneg _) (by positivity))
    (mul_le_mul (D.labelProd_bound v l lane hB x pos) hmark (abs_nonneg _) (by unfold crudeArm; positivity))).trans_eq
  unfold markedChange; ring

def shiftPair (T : ℝ) (x : Times k) : Times k := (shiftArm T x.1,shiftArm T x.2)

theorem shift_events (T : ℝ≥0) (x : Times k) (hx : 0 ≤ atLabel x.1 0) :
    shiftPair T x ∈ pairEvents k ↔ x ∈ pairEvents k := by
  change ((0 ≤ (T:ℝ)+atLabel x.1 0 ∧ ∀ i, (T:ℝ)+atLabel x.1 0 ≤ T+x.1 i ∧ T+x.1 i ≤ T+atLabel x.1 (2*k)) ∧
    (0 ≤ (T:ℝ)+atLabel x.2 0 ∧ ∀ i, (T:ℝ)+atLabel x.2 0 ≤ T+x.2 i ∧ T+x.2 i ≤ T+atLabel x.2 (2*k)) ∧
    (T:ℝ)+atLabel x.1 (2*k) ≤ T+atLabel x.2 0) ↔ _
  simp only [add_le_add_iff_left]
  constructor
  · rintro ⟨⟨_,hw⟩,⟨_,hr⟩,hz⟩
    exact ⟨⟨hx,hw⟩,⟨hx.trans (((hw 0).1.trans (hw 0).2).trans hz),hr⟩,hz⟩
  · rintro ⟨⟨w,hw⟩,⟨r,hr⟩,hz⟩
    exact ⟨⟨add_nonneg T.2 w,hw⟩,⟨add_nonneg T.2 r,hr⟩,hz⟩

def jointKernel (D : ScoreDesign k S) (x : Times k) : ℝ :=
  |D.span (atLabel x.1 (2*k)-atLabel x.1 0)| * D.delay (atLabel x.2 0-atLabel x.1 (2*k))*
    |D.span (atLabel x.2 (2*k)-atLabel x.2 0)|

theorem pair_factor (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (x : Times k) :
    D.pairValue u l x = D.jointKernel x*(D.markedLabels u l (4/100) x.1*D.markedLabels u l (5/100) x.2) := by
  unfold pairValue jointKernel arm markedLabels; ring

theorem young_pair_change (D : ScoreDesign k S) (T : ℝ≥0) (a : Past 1 T) (v : Input 1) (l : Fin S)
    (x : Times k) {m K X price : ℝ} (hm : 0 ≤ m) (hx : x ∈ pairEvents k)
    (start : m ≤ atLabel x.1 0) (hK : 0 ≤ K) (hX : 1 ≤ X)
    (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1) (hl : ∀ p q : ℝ, |D.bell p-D.bell q| ≤ K*|p-q|)
    (width : ∀ j ≤ k, 1/D.width j ≤ X) (vwidth : 1/D.velocityWidth ≤ X)
    (span : ∀ z, 0 ≤ z → |D.span z| ≤ exp (-z))
    (delay : ∀ z, 0 ≤ z → |D.delay z| ≤ exp (price-z))
    (mark : ∀ t ∈ ({atLabel x.1 (2*k), atLabel x.2 (2*k)} : Set ℝ),
      |terminalMark (concat T a v) (T+t)-terminalMark v t| ≤ 9*exp (-t)) :
    |D.signedPair (concat T a v) l (shiftPair T x)-D.signedPair v l x| ≤
      (2*(crudeArm k*10)*markedChange k K X)*exp price*exp (-m) := by
  have hxs := (shift_events T x (hm.trans start)).mpr hx
  rw [signedPair,Set.indicator_of_mem hxs,signedPair,Set.indicator_of_mem hx,pair_factor,pair_factor]
  have eqK : D.jointKernel (shiftPair T x) = D.jointKernel x := by simp [jointKernel,shiftPair,shiftArm,atLabel]
  rw [eqK,← mul_sub,abs_mul]
  obtain ⟨⟨_,hw⟩,⟨_,hr⟩,hd⟩ := hx
  have we := (hw 0).1.trans (hw 0).2
  have re := (hr 0).1.trans (hr 0).2
  have wr i := start.trans (hw i).1
  have rr i := start.trans (we.trans (hd.trans (hr i).1))
  have s1 := (span _ (sub_nonneg.mpr we)).trans (exp_le_one_iff.mpr (by linarith))
  have s2 := (span _ (sub_nonneg.mpr re)).trans (exp_le_one_iff.mpr (by linarith))
  have d := (delay _ (sub_nonneg.mpr hd)).trans (exp_le_exp.mpr (by linarith : price-(atLabel x.2 0-atLabel x.1 (2*k)) ≤ price))
  have ker : |D.jointKernel x| ≤ exp price := by
    rw [jointKernel,abs_mul,abs_mul,abs_abs,abs_abs]
    simpa only [one_mul,mul_one] using mul_le_mul (mul_le_mul s1 d (abs_nonneg _) zero_le_one)
      s2 (abs_nonneg _) (mul_nonneg zero_le_one (exp_pos _).le)
  have dw := D.markedLabels_change T a v l (4/100) x.1 hm wr hK hX hB hl width vwidth (mark _ (by simp))
  have dr := D.markedLabels_change T a v l (5/100) x.2 hm rr hK hX hB hl width vwidth (mark _ (by simp))
  have bw := D.markedLabels_bound v l (4/100) hB x.1 (fun i => hm.trans (wr i))
  have br := D.markedLabels_bound (concat T a v) l (5/100) hB (shiftArm T x.2) (fun i => add_nonneg T.2 (hm.trans (rr i)))
  have nC : 0 ≤ markedChange k K X := by unfold markedChange gateChange crudeArm; positivity
  apply (mul_le_mul ker ((mul_change ..).trans (add_le_add (mul_le_mul dw br (abs_nonneg _) (mul_nonneg nC (exp_pos _).le))
    (mul_le_mul bw dr (abs_nonneg _) (by unfold crudeArm; positivity)))) (abs_nonneg _) (exp_pos _).le).trans_eq
  ring

end PredictiveMemory.CubicExperiment.ScoreDesign
