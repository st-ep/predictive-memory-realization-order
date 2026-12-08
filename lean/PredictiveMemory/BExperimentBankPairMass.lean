import PredictiveMemory.BExperimentBankGain
import PredictiveMemory.CubicRateSize
import PredictiveMemory.CubicHandoffBudget

/-! The absolute cost of any pair of moving passes is the product of two
four-unit strip budgets times its actual delay-envelope value, uniformly
in the overall observation time. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal BigOperators NNReal
namespace PredictiveMemory.CubicExperiment.ScoreDesign
variable {k S : ℕ}

def terminalStrip (k : ℕ) (a b : ℝ) := (fun x : ArmTimes k => atLabel x (2*k)) ⁻¹' Icc a b

theorem strip_join {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : α → ℝ) (f : α → ℝ≥0∞)
    {τ : ℝ} {M : ℝ≥0∞} (hm : ∀ b : ℝ, (∫⁻ x in g ⁻¹' Icc (b-τ) b, f x ∂μ) ≤ M)
    (n : ℕ) (a : ℝ) :
    (∫⁻ x in g ⁻¹' Icc a (a+(n+1)*τ), f x ∂μ) ≤ (n+1:ℕ)*M := by
  induction n with
  | zero => simpa using hm (a+τ)
  | succ n ih =>
    let b := a+((n:ℝ)+1)*τ
    let c := a+((n.succ:ℝ)+1)*τ
    have e : c-τ=b := by dsimp [c,b]; push_cast; ring
    have sub : g ⁻¹' Icc a c ⊆ (g ⁻¹' Icc a b) ∪ g ⁻¹' Icc (c-τ) c := by
      intro x hx
      by_cases h : g x ≤ b
      · exact Or.inl ⟨hx.1,h⟩
      · exact Or.inr ⟨e ▸ (lt_of_not_ge h).le,hx.2⟩
    apply (lintegral_mono_set sub).trans ((lintegral_union_le ..).trans _)
    calc _ ≤ ((n+1:ℕ):ℝ≥0∞)*M+M := add_le_add ih (hm c)
         _ = _ := by push_cast; ring

theorem arm_four_strip (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lane a : ℝ) {M : ℝ≥0∞}
    (hm : ∀ b, (∫⁻ x in terminalStrip k (b-windowLength) b, D.armDensity u l lane x) ≤ M) :
    (∫⁻ x in terminalStrip k a (a+4), D.armDensity u l lane x) ≤ 4000*M := by
  have h := strip_join (μ:=volume) (fun x : ArmTimes k => atLabel x (2*k)) (D.armDensity u l lane)
    (τ:=windowLength) hm 3999 a
  norm_num [windowLength] at h; exact h

/-- The kernel regularity and normalized arm masses are the already proved
arbitrary-input window estimates. Only the particular pair's lag enters K. -/
theorem physical_pair_mass (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (t : ℝ≥0) (A : Set (Times k))
    (hA : MeasurableSet A) (hD : A ⊆ domain k t) {w r K Z M : ℝ}
    (hK : 0 ≤ K) (hZ : 0 ≤ Z) (hM : 0 ≤ M)
    (hbox : A ⊆ (terminalStrip k w (w+4)) ×ˢ (terminalStrip k r (r+4)))
    (hd : ∀ x ∈ A, |D.delay (atLabel x.2 0-atLabel x.1 (2*k))| ≤ K)
    (hz : ∀ x ∈ A, |D.smoothing (t-atLabel x.2 (2*k))| ≤ Z)
    (hw : ∀ b, (∫⁻ x in terminalStrip k (b-windowLength) b, D.armDensity u l (4/100) x) ≤ ENNReal.ofReal M)
    (hr : ∀ b, (∫⁻ x in terminalStrip k (b-windowLength) b, D.armDensity u l (5/100) x) ≤ ENNReal.ofReal M) :
    (∫ x in A, |D.integrand u l t x|) ≤ K*Z*(4000*M)^2 := by
  let W := D.armDensity u l (4/100)
  let R := D.armDensity u l (5/100)
  let E := terminalStrip k w (w+4)
  let F := terminalStrip k r (r+4)
  let C := ENNReal.ofReal (K*Z)
  have hC : 0 ≤ K*Z := mul_nonneg hK hZ
  have ht := (D.integrable_integrand u l t).mono_set hD
  have basic (x : Times k) (hx : x ∈ A) :
      ENNReal.ofReal |D.integrand u l t x| ≤ C*(W x.1*R x.2) := by
    obtain ⟨h0,hwr,hend,hh⟩ := hD hx
    have evw : x.1 ∈ armEvents k := ⟨h0,fun i => (hh i).1⟩
    have evr : x.2 ∈ armEvents k := ⟨h0.trans (((hh 0).1.1.trans (hh 0).1.2).trans hwr),fun i => (hh i).2⟩
    simp only [W,R,armDensity,indicator_of_mem evw,indicator_of_mem evr,C,← ENNReal.ofReal_mul (abs_nonneg _),← ENNReal.ofReal_mul hC]
    apply ENNReal.ofReal_le_ofReal
    simp only [integrand,kernelProduct,abs_mul]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul (hd x hx) (hz x hx) (abs_nonneg _) hK)
      (show 0 ≤ |D.arm u l (4/100) x.1| *|terminalMark u (atLabel x.1 (2*k))| *(|D.arm u l (5/100) x.2| *|terminalMark u (atLabel x.2 (2*k))|) by positivity)).trans_eq' (by ring)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ K*Z*(4000*M)^2)).mp
  rw [ofReal_integral_eq_lintegral_ofReal ht.abs (.of_forall (fun _ => abs_nonneg _))]
  calc _ ≤ ∫⁻ x in A, C*(W x.1*R x.2) := lintegral_mono_ae ((ae_restrict_iff' hA).mpr (.of_forall basic))
       _ ≤ ∫⁻ x in E ×ˢ F, C*(W x.1*R x.2) := lintegral_mono_set hbox
       _ = C*((∫⁻ x in E, W x)*(∫⁻ y in F, R y)) := by
          change (∫⁻ x in E ×ˢ F, _ ∂((volume : Measure (ArmTimes k)).prod volume))=_
          have mw : Measurable W := D.armDensity_meas .. 
          have mr : Measurable R := D.armDensity_meas ..
          rw [← Measure.prod_restrict E F,lintegral_const_mul (f:=fun x : Times k => W x.1*R x.2) C ((mw.comp measurable_fst).mul (mr.comp measurable_snd)),
            lintegral_prod_mul mw.aemeasurable mr.aemeasurable]
       _ ≤ C*((4000*ENNReal.ofReal M)*(4000*ENNReal.ofReal M)) :=
          mul_le_mul_right (mul_le_mul' (D.arm_four_strip _ _ _ _ hw) (D.arm_four_strip _ _ _ _ hr)) _
       _ = _ := by simp [C,ENNReal.ofReal_mul hC,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4000),sq,hM]

end PredictiveMemory.CubicExperiment.ScoreDesign
