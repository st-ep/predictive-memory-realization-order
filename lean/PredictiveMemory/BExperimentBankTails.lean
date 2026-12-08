import PredictiveMemory.BExperimentBankBoxes
import PredictiveMemory.CubicLabelWindow

/-! Errors from bad marker/bridge gates, a wrong velocity lane, or an arm
spanning multiple cycles. The bounds act directly on the ideal score. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped NNReal BigOperators
namespace PredictiveMemory.CubicExperiment.ScoreDesign
variable {k S : ℕ}

private theorem range_prod {ι : Type*} [Fintype ι] (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i, f i ∈ Icc (0:ℝ) 1) : (∏ i ∈ s, f i) ∈ Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun i _ => (h i).1),
    (Finset.prod_le_prod (fun i _ => (h i).1) (fun i _ => (h i).2)).trans_eq (by simp)⟩

theorem arm_le_lastProduct (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lane : ℝ) (x : ArmTimes k)
    (hx : ∀ i, 0 ≤ x i) (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1) :
    |D.arm u l lane x| ≤ |D.span (atLabel x (2*k)-atLabel x 0)| * (2:ℝ)^(2*k+1) * ∏ i, D.lastGate u l lane i x := by
  rw [arm,abs_mul,abs_abs,Finset.abs_prod,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (Finset.prod_le_prod (s:=Finset.univ) (fun _ _ => abs_nonneg _)
    (fun i _ => D.abs_label_le_lastGate u l lane i x (hx i) hB)).trans_eq (by simp [Finset.prod_mul_distrib])

/-- Only a single failed spatial/velocity gate, or a single long-span time
kernel, is needed to suppress a whole arm. -/
theorem arm_tail (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lane : ℝ) (x : ArmTimes k)
    (hx : ∀ i, 0 ≤ x i) (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (he : |D.span (atLabel x (2*k)-atLabel x 0)| ≤ 1)
    (bad : |D.span (atLabel x (2*k)-atLabel x 0)| ≤ δ ∨ ∃ q, D.lastGate u l lane q x ≤ δ) :
    |D.arm u l lane x| ≤ (2:ℝ)^(2*k+1)*δ := by
  classical
  let f := fun i => D.lastGate u l lane i x
  have hgate (i) : f i ∈ Icc (0:ℝ) 1 := D.lastGate_range u l lane hB i x
  apply (D.arm_le_lastProduct u l lane x hx hB).trans
  rw [mul_comm _ ((2:ℝ)^(2*k+1)),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases bad with ht | ⟨q,hq⟩
  · exact (mul_le_mul ht (range_prod Finset.univ f hgate).2 (range_prod Finset.univ f hgate).1 hδ).trans_eq (mul_one _)
  · have hrest := range_prod (Finset.univ.erase q) f hgate
    have hg : ∏ i, f i ≤ δ := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ q)]
      simpa using mul_le_mul hrest.2 hq (hgate q).1 zero_le_one
    simpa using mul_le_mul he hg (range_prod Finset.univ f hgate).1 zero_le_one

/-- The bounded time horizon charges the full volume only for negligible
tails. A spatial or temporal tail may be arbitrarily small pointwise. -/
theorem integral_tail (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (t : ℝ≥0)
    (B : Set (Times k)) (hB : B ⊆ domain k t) {δ : ℝ} (hδ : 0 ≤ δ)
    (htail : ∀ᵐ x ∂volume.restrict B, |D.integrand u l t x| ≤ δ) :
    |∫ x in B, D.integrand u l t x| ≤ δ*((t:ℝ)^(2*k+1))^2 := by
  let lo : ArmTimes k := fun _ => 0
  let hi : ArmTimes k := fun _ => t
  let box := Icc lo hi ×ˢ Icc lo hi
  have hbox : B ⊆ box := by
    intro x hx
    obtain ⟨h₀,hwr,hend,h⟩ := hB hx
    have hw : atLabel x.1 0 ≤ atLabel x.1 (2*k) := (h 0).1.1.trans (h 0).1.2
    have hr : atLabel x.2 0 ≤ atLabel x.2 (2*k) := (h 0).2.1.trans (h 0).2.2
    exact ⟨⟨fun i => h₀.trans (h i).1.1,fun i => (h i).1.2.trans (hwr.trans (hr.trans hend))⟩,
      ⟨fun i => h₀.trans (hw.trans (hwr.trans (h i).2.1)),fun i => (h i).2.2.trans hend⟩⟩
  have hfin : volume box ≠ ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  have hfin' : volume B ≠ ⊤ := lt_top_iff_ne_top.mp ((measure_mono hbox).trans_lt hfin.lt_top)
  have hint := (D.integrable_integrand u l t).mono_set hB
  have hmass := integral_mono_ae hint.abs (integrableOn_const (μ:=volume) (s:=B) (C:=δ) hfin') htail
  rw [setIntegral_const,smul_eq_mul] at hmass
  have hh : volume.real B ≤ volume.real box := ENNReal.toReal_mono hfin (measure_mono hbox)
  have hdim : volume.real box = ((t:ℝ)^(2*k+1))^2 := by
    change volume.real ((Icc lo hi) ×ˢ (Icc lo hi)) = _
    rw [box_volume lo hi lo hi (fun _ => t.2) (fun _ => t.2)]
    simp [lo,hi,pow_two]
  exact (abs_integral_le_integral_abs (μ:=volume.restrict B)).trans (hmass.trans
    ((mul_le_mul_of_nonneg_right hh hδ).trans_eq (by rw [hdim,mul_comm])))

end PredictiveMemory.CubicExperiment.ScoreDesign
