import PredictiveMemory.BExperimentBankHistories
import PredictiveMemory.CubicTranslatedRate

/-! Exact signed mass on a matched core in the two physical histories.
The two kernel weights may differ, but both multiply the same absolute bin
entry after the write and its common signed read are paired. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped BigOperators NNReal
namespace PredictiveMemory.CubicExperiment.ScoreDesign
variable {k S : ℕ}

def clockBox (D : ScoreDesign k S) (l : Fin S) (start lane : ℝ) :=
  Icc (D.clockLo l start lane) (D.clockHi l start lane)

def pairBox (D : ScoreDesign k S) (l : Fin S) (w r : ℝ) :=
  D.clockBox l w (4/100) ×ˢ D.clockBox l r (5/100)

def coreWeight (D : ScoreDesign k S) (l : Fin S) (w r : ℝ) (u : Input 1) (t : ℝ≥0) :=
  ∫ x in D.pairBox l w r, D.kernelProduct u l t x

/-- Neither averaging over discontinuous controls nor selecting an a.e.
representative changes the payload factor on a positive-measure core box. -/
theorem core_factor (D : ScoreDesign k S) (l : Fin S) (w r : ℝ) (u : Input 1) (t : ℝ≥0) {v f : ℝ}
    (hw : ∀ᵐ q, q ∈ Icc (D.clockLo l w (4/100) (Fin.last (2*k))) (D.clockHi l w (4/100) (Fin.last (2*k))) →
      terminalMark u q=v/10)
    (hr : ∀ᵐ q, q ∈ Icc (D.clockLo l r (5/100) (Fin.last (2*k))) (D.clockHi l r (5/100) (Fin.last (2*k))) →
      terminalMark u q=f/10) :
    (∫ x in D.pairBox l w r, D.integrand u l t x) = D.coreWeight l w r u t*v*f/100 := by
  let i := Fin.last (2*k)
  have hx := (Measure.quasiMeasurePreserving_eval (fun _ : Fin (2*k+1) => (volume : Measure ℝ)) i).tendsto_ae
  have H₁ := (Measure.quasiMeasurePreserving_fst (μ:=volume) (ν:=(volume : Measure (ArmTimes k)))).tendsto_ae (hx hw)
  have H₂ := (Measure.quasiMeasurePreserving_snd (μ:=(volume : Measure (ArmTimes k))) (ν:=volume)).tendsto_ae (hx hr)
  have hB : MeasurableSet (D.pairBox l w r) := measurableSet_Icc.prod measurableSet_Icc
  calc
    _ = ∫ x in D.pairBox l w r, D.kernelProduct u l t x*(v/10)*(f/10) := by
      apply setIntegral_congr_ae hB
      filter_upwards [H₁,H₂] with x h₁ h₂ hmem
      change x ∈ Icc _ _ ×ˢ Icc _ _ at hmem
      rw [integrand,atLabel_last,atLabel_last,h₁ ⟨hmem.1.1 i,hmem.1.2 i⟩,h₂ ⟨hmem.2.1 i,hmem.2.2 i⟩]
    _ = _ := by rw [integral_mul_const,integral_mul_const,coreWeight]; ring

theorem coreWeight_lower (D : ScoreDesign k S) (l : Fin S) (w r : ℝ) (u : Input 1) (t : ℝ≥0)
    {bw br delay smooth : ℝ} (hw : 0 ≤ bw) (hr : 0 ≤ br) (hd : 0 ≤ delay) (hs : 0 ≤ smooth)
    (hW : ∀ x ∈ D.clockBox l w (4/100), bw ≤ D.arm u l (4/100) x)
    (hR : ∀ x ∈ D.clockBox l r (5/100), br ≤ D.arm u l (5/100) x)
    (hD : ∀ x ∈ D.pairBox l w r, delay ≤ D.delay (atLabel x.2 0-atLabel x.1 (2*k)))
    (hS : ∀ x ∈ D.pairBox l w r, smooth ≤ D.smoothing (t-atLabel x.2 (2*k))) :
    (bw*delay*br*smooth)*(D.widthMass/(32*(4/100:ℝ))^(2*k+1))*(D.widthMass/(32*(5/100:ℝ))^(2*k+1)) ≤
      D.coreWeight l w r u t := by
  let box := D.pairBox l w r
  have hc : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have h := setIntegral_mono_on (μ:=volume) (s:=box) (integrableOn_const hc.measure_ne_top)
    ((D.cont_product u l t).continuousOn.integrableOn_compact hc) (measurableSet_Icc.prod measurableSet_Icc)
    (f:=fun _ => bw*delay*br*smooth) (g:=D.kernelProduct u l t) (fun x hx => by
      have a := hW _ hx.1; have b := hR _ hx.2; have c := hD _ hx; have d := hS _ hx
      exact mul_le_mul (mul_le_mul (mul_le_mul a c hd (hw.trans a)) b hr (mul_nonneg (hw.trans a) (hd.trans c))) d hs
        (mul_nonneg (mul_nonneg (hw.trans a) (hd.trans c)) (hr.trans b)))
  rw [setIntegral_const,smul_eq_mul] at h
  have hv : volume.real box = (D.widthMass/(32*(4/100:ℝ))^(2*k+1))*(D.widthMass/(32*(5/100:ℝ))^(2*k+1)) := by
    rw [show box=Icc _ _ ×ˢ Icc _ _ from rfl,
      box_volume _ _ _ _ (D.clockLo_le l w (by norm_num : (0:ℝ)<4/100)) (D.clockLo_le l r (by norm_num : (0:ℝ)<5/100)),
      clock_volume,clock_volume]
  rw [hv] at h
  apply le_trans _ h
  exact le_of_eq (by ring)

/-- The exact bin sign is preserved on matched cores, including zero entries.
This conclusion compares two inputs at the same time and uses their separate
kernel weights, which can depend on the written sign. -/
theorem matched_core_gap (D : ScoreDesign k S) (l : Fin S) (w r : ℝ) (u v : Input 1) (t : ℝ≥0) (a m : ℝ)
    (hu : (∫ x in D.pairBox l w r, D.integrand u l t x)=D.coreWeight l w r u t*a*sign a/100)
    (hv : (∫ x in D.pairBox l w r, D.integrand v l t x)=D.coreWeight l w r v t*(-a)*sign a/100)
    (h₀ : m ≤ D.coreWeight l w r u t) (h₁ : m ≤ D.coreWeight l w r v t) :
    (m/50)*|a| ≤ (∫ x in D.pairBox l w r, D.integrand u l t x)-(∫ x in D.pairBox l w r, D.integrand v l t x) := by
  rw [hu,hv]
  linarith only [signed_matched_entry (x:=a) h₀ h₁]

end PredictiveMemory.CubicExperiment.ScoreDesign
