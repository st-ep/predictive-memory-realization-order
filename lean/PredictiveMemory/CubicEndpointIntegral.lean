import PredictiveMemory.CubicTranslatedRate

/-! Fubini with both endpoints retained. All internal event variables are
integrated independently between the two endpoints. -/
noncomputable section
open Real Set MeasureTheory Filter
namespace PredictiveMemory.CubicExperiment.Endpoint
abbrev Internal (m : ℕ) := Fin m → ℝ
abbrev Labels (m : ℕ) := Fin (m+2) → ℝ

def assemble (m : ℕ) (s t : ℝ) (p : Internal m) : Labels m :=
  Fin.snoc (Fin.cons s p) t

def chart (m : ℕ) : ℝ × (ℝ × Internal m) ≃ᵐ Labels m :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+2) => ℝ) (Fin.last (m+1))).symm

theorem chart_volume (m : ℕ) : MeasurePreserving (chart m) volume volume :=
  ((volume_preserving_piFinSuccAbove (fun _ : Fin (m+2) => ℝ) (Fin.last (m+1))).symm).comp
    ((MeasurePreserving.id (volume : Measure ℝ)).prod
      ((volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0).symm))

theorem chart_apply (m : ℕ) (t s : ℝ) (p : Internal m) : chart m (t,s,p)=assemble m s t p := by
  change @Fin.insertNth (m+1) (fun _ => ℝ) (Fin.last (m+1)) t (@Fin.insertNth m (fun _ => ℝ) 0 s p) = _
  rw [Fin.insertNth_zero',Fin.insertNth_last']; rfl

@[simp] theorem assemble_zero (m : ℕ) (s t : ℝ) (p : Internal m) : assemble m s t p 0 = s := by
  change assemble m s t p (0 : Fin (m+1)).castSucc = _
  simp [assemble]

@[simp] theorem assemble_last (m : ℕ) (s t : ℝ) (p : Internal m) :
    assemble m s t p (Fin.last (m+1)) = t := by simp [assemble]

@[simp] theorem assemble_internal (m : ℕ) (s t : ℝ) (p : Internal m) (i : Fin m) :
    assemble m s t p i.succ.castSucc = p i := by rw [assemble,Fin.snoc_castSucc,Fin.cons_succ]

def portion (m : ℕ) (h : ℝ) : Set (Labels m) := {x | 0 ≤ x 0 ∧ x (Fin.last (m+1)) ≤ h ∧
    ∀ i, x 0 ≤ x i ∧ x i ≤ x (Fin.last (m+1))}

theorem portion_meas (m : ℕ) (h : ℝ) : MeasurableSet (portion m h) := by
  unfold portion; simp only [setOf_and,setOf_forall]; measurability

theorem portion_chart (m : ℕ) (s t h : ℝ) (p : Internal m) :
    assemble m s t p ∈ portion m h ↔ t ∈ Icc 0 h ∧ s ∈ Icc 0 t ∧ p ∈ Icc (fun _ => s) (fun _ => t) := by
  simp only [portion,mem_setOf_eq,assemble_zero,assemble_last]
  constructor
  · rintro ⟨hs,ht,b⟩
    have hst := (b 0).2; rw [assemble_zero] at hst
    refine ⟨⟨hs.trans hst,ht⟩,⟨hs,hst⟩,fun i => ?_,fun i => ?_⟩
    · simpa only [assemble_internal] using (b i.succ.castSucc).1
    · simpa only [assemble_internal] using (b i.succ.castSucc).2
  · rintro ⟨ht,hs,hp⟩
    refine ⟨hs.1,ht.2,fun i => ?_⟩
    refine Fin.lastCases (by simpa using hs.2) (fun j => ?_) i
    refine Fin.cases (by simpa using hs.2) (fun j => ?_) j
    simpa only [assemble_internal] using And.intro (hp.1 j) (hp.2 j)

theorem integral_portion {m : ℕ} {h : ℝ} (hh : 0 ≤ h) (f : Labels m → ℝ) (hf : IntegrableOn f (portion m h)) :
    (∫ x in portion m h,f x) = ∫ t in (0:ℝ)..h, ∫ s in (0:ℝ)..t,
      ∫ p in Icc (fun _ : Fin m => s) (fun _ => t), f (assemble m s t p) := by
  let F := (portion m h).indicator f
  let G := fun t : ℝ => ∫ s in (0:ℝ)..t, ∫ p in Icc (fun _ : Fin m => s) (fun _ => t), f (assemble m s t p)
  have iF : Integrable F := (integrable_indicator_iff (portion_meas m h)).mpr hf
  have iA : Integrable (fun a => F (chart m a)) ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) :=
    ((chart_volume m).integrable_comp_emb (chart m).measurableEmbedding).mpr iF
  rw [← integral_indicator (portion_meas m h),intervalIntegral.integral_of_le hh,← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  change (∫ x, F x) = ∫ t, (Icc 0 h).indicator G t
  rw [← (chart_volume m).integral_comp' F]
  change (∫ x, F (chart m x) ∂(volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) = _
  rw [integral_prod _ iA]
  apply integral_congr_ae
  filter_upwards [iA.prod_right_ae] with t it
  rw [integral_prod _ it]
  by_cases ht : t ∈ Icc 0 h
  · rw [indicator_of_mem ht]
    dsimp only [G]
    rw [intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc,← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [] with s
    by_cases hs : s ∈ Icc 0 t
    · rw [indicator_of_mem hs,← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      filter_upwards [] with p
      by_cases hp : p ∈ Icc (fun _ => s) (fun _ => t)
      · simp only [F,chart_apply,indicator_of_mem ((portion_chart m s t h p).mpr ⟨ht,hs,hp⟩),indicator_of_mem hp]
      · have no : assemble m s t p ∉ portion m h := fun e => hp ((portion_chart ..).mp e).2.2
        simp [F,chart_apply,no,hp]
    · have no (p : Internal m) : assemble m s t p ∉ portion m h := fun e => hs ((portion_chart ..).mp e).2.1
      simp [F,chart_apply,hs,no]
  · have no (s : ℝ) (p : Internal m) : assemble m s t p ∉ portion m h := fun e => ht ((portion_chart ..).mp e).1
    simp [F,chart_apply,ht,no]

end PredictiveMemory.CubicExperiment.Endpoint
