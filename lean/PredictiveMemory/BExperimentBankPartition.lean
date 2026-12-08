import PredictiveMemory.BExperimentBankRemainder

/-! Integrate the signed score over the full domain. Matched boxes are
disjoint. A point outside those boxes pays the negligible tail once, or the
absolute score on an explicit off-diagonal slot rectangle. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped BigOperators NNReal
namespace PredictiveMemory.CubicExperiment.Calendar.Schedule
open Replay ScoreDesign
variable {k S J : ℕ} {D : ScoreDesign k S}

theorem charge_partition {X I K : Type*} [MeasurableSpace X] [Fintype I] [Fintype K]
    {μ : Measure X} (A : Set X) (cores : I → Set X) (off : K → Set X) (f : X → ℝ)
    (hf : IntegrableOn f A μ) (hfin : μ A ≠ ⊤) (hc : ∀ i, MeasurableSet (cores i))
    (ho : ∀ j, MeasurableSet (off j)) (hsub : ∀ i, cores i ⊆ A)
    (huniq : ∀ x i j, x ∈ cores i → x ∈ cores j → i=j) {err : ℝ} (herr : 0 ≤ err)
    (haway : ∀ᵐ x ∂μ.restrict A, (∀ j, x ∉ off j) → -err ≤ f x) :
    (∑ i, ∫ x in cores i, f x ∂μ) - (∑ j, ∫ x in off j ∩ A, |f x| ∂μ) - μ.real A*err ≤ ∫ x in A, f x ∂μ := by
  classical
  let diag i := (cores i).indicator f
  let cost j := (off j).indicator (fun x => |f x|)
  have cost0 (j : K) (x : X) : 0 ≤ cost j x := indicator_nonneg (fun _ _ => abs_nonneg _) _
  have point : ∀ᵐ x ∂μ.restrict A, (∑ i : I, diag i x)-(∑ j : K, cost j x)-err ≤ f x := by
    filter_upwards [haway] with x hgap
    by_cases h : ∃ i, x ∈ cores i
    · obtain ⟨i,hi⟩ := h
      have eq : ∑ j : I, diag j x=f x := by
        rw [Finset.sum_eq_single i (fun j _ hji => indicator_of_notMem (fun hz => hji (huniq x j i hz hi)) _)
          (by simp)]
        exact indicator_of_mem hi _
      rw [eq]; linarith [Finset.sum_nonneg (s:=Finset.univ) (fun j _ => cost0 j x)]
    · push_neg at h
      simp only [diag,fun i => indicator_of_notMem (h i) f,Finset.sum_const_zero,zero_sub]
      by_cases hbad : ∃ j, x ∈ off j
      · obtain ⟨j,hj⟩ := hbad
        have hsingle := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => cost j x) (fun j _ => cost0 j x) (Finset.mem_univ j)
        change cost j x ≤ ∑ i, cost i x at hsingle
        rw [show cost j x=|f x| from indicator_of_mem hj _] at hsingle
        linarith [neg_abs_le (f x)]
      · push_neg at hbad
        linarith [hgap hbad,Finset.sum_nonneg (s:=Finset.univ) (fun j _ => cost0 j x)]
  have di (i) : Integrable (diag i) (μ.restrict A) := hf.indicator (hc i)
  have ci (j) : Integrable (cost j) (μ.restrict A) := hf.abs.indicator (ho j)
  have ih := integral_mono_ae (((integrable_finset_sum _ (fun i _ => di i)).sub (integrable_finset_sum _ (fun j _ => ci j))).sub
    (integrableOn_const (C:=err) hfin)) hf point
  simp only [Pi.sub_apply] at ih
  have di' : Integrable (fun x => ∑ i, diag i x) (μ.restrict A) := integrable_finset_sum _ (fun i _ => di i)
  have ci' : Integrable (fun x => ∑ j, cost j x) (μ.restrict A) := integrable_finset_sum _ (fun j _ => ci j)
  have dif : Integrable (fun x => (∑ i, diag i x)-(∑ j, cost j x)) (μ.restrict A) := di'.sub ci'
  rw [integral_sub dif (integrableOn_const (C:=err) hfin), integral_sub di' ci',
    integral_finset_sum _ (fun i _ => di i),integral_finset_sum _ (fun j _ => ci j),setIntegral_const,smul_eq_mul] at ih
  have eq (i) : (∫ x in A, diag i x ∂μ)=∫ x in cores i, f x ∂μ := by
    dsimp only [diag]
    rw [integral_indicator (hc i),Measure.restrict_restrict (hc i),inter_eq_left.mpr (hsub i)]
  have eq' (j) : (∫ x in A, cost j x ∂μ)=∫ x in off j ∩ A, |f x| ∂μ := by
    dsimp only [cost]
    rw [integral_indicator (ho j),Measure.restrict_restrict (ho j)]
  simpa only [eq,eq'] using ih

def offRegion (g : Schedule D J) {R : ℕ} (p q : Fin R × Fin J) : Set (Times k) :=
  if p=q then ∅ else g.region p.1 p.2 q.1 q.2

private theorem offRegion_meas (g : Schedule D J) {R : ℕ} (p q : Fin R × Fin J) :
    MeasurableSet (g.offRegion p q) := by unfold offRegion; split_ifs <;> first | exact MeasurableSet.empty | exact g.region_meas ..

theorem domain_volume {k : ℕ} (t : ℝ≥0) :
    volume (domain k t) ≠ ⊤ ∧ volume.real (domain k t) ≤ ((t:ℝ)^(2*k+1))^2 := by
  let lo : ArmTimes k := fun _ => 0
  let hi : ArmTimes k := fun _ => t
  let box := (Icc lo hi) ×ˢ (Icc lo hi)
  have sub : domain k t ⊆ box := by
    intro x hx
    obtain ⟨h0,hwr,hend,h⟩ := hx
    have wr := (h 0).1.1.trans (h 0).1.2
    have rr := (h 0).2.1.trans (h 0).2.2
    exact ⟨⟨fun i => h0.trans (h i).1.1,fun i => (h i).1.2.trans (hwr.trans (rr.trans hend))⟩,
      ⟨fun i => h0.trans (wr.trans (hwr.trans (h i).2.1)),fun i => (h i).2.2.trans hend⟩⟩
  have finite : volume box ≠ ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  have sz : volume.real box=((t:ℝ)^(2*k+1))^2 := by
    rw [show box=Icc lo hi ×ˢ Icc lo hi by rfl,box_volume lo hi lo hi (fun _ => t.2) (fun _ => t.2)]
    simp [lo,hi,sq]
  exact ⟨((measure_mono sub).trans_lt finite.lt_top).ne,(ENNReal.toReal_mono finite (measure_mono sub)).trans sz.le⟩

theorem leaf_partition (g : Schedule D J) (ps : List (WriteSphere (J*S/4))) (hR : 0 < ps.length) (hH : 0 < (g.H:ℝ))
    (side : Bool) (l : Fin S) {δ : ℝ} (hk : TailKernels D g.margin δ) (geom : TreeGeometry D l g.margin) :
    let t : ℝ≥0 := ps.length*(3*g.H+J*g.P)
    let f := fun x => D.integrand (g.input ps side) l t x
    (∑ p : Fin ps.length × Fin J, ∫ x in g.diagonalBox l p.1 p.2, signed side (f x)) -
      (∑ z : (Fin ps.length × Fin J) × (Fin ps.length × Fin J), ∫ x in g.offRegion z.1 z.2 ∩ domain k t, |f x|) -
      ((t:ℝ)^(2*k+1))^2*rawTail k δ ≤ ∫ x in domain k t, signed side (f x) := by
  let t : ℝ≥0 := ps.length*(3*g.H+J*g.P)
  let f := fun x => D.integrand (g.input ps side) l t x
  have eq : (t:ℝ)=(ps.length:ℝ)*blockLength J g.P g.H := by simp [t,blockLength]
  let C := fun p : Fin ps.length × Fin J => g.diagonalBox l p.1 p.2
  let E := fun z : (Fin ps.length × Fin J) × (Fin ps.length × Fin J) => g.offRegion z.1 z.2
  have su (i) : C i ⊆ domain k t := eq ▸ (g.diagonalBox_domain l i.1 i.2 geom)
  have uniq (x) (p q : Fin ps.length × Fin J) (hp : x ∈ C p) (hq : x ∈ C q) : p=q := by
    have a := g.region_unique hH p.1 q.1 p.1 q.1 p.2 q.2 p.2 q.2 (g.diagonalBox_region _ _ _ hp) (g.diagonalBox_region _ _ _ hq)
    exact Prod.ext a.1 a.2.1
  have hσ : ∀ x, |signed side (f x)|=|f x| := by intro x; cases side <;> simp [signed]
  have hi : IntegrableOn (fun x => signed side (f x)) (domain k t) := by
    cases side <;> first | exact (D.integrable_integrand _ _ _).neg | exact D.integrable_integrand _ _ _
  have hv := domain_volume (k:=k) t
  have herr : 0 ≤ rawTail k δ := by unfold rawTail; positivity [hk.tail_nonneg]
  have haway : ∀ᵐ x ∂volume.restrict (domain k t), (∀ j, x ∉ E j) → -rawTail k δ ≤ signed side (f x) := by
    filter_upwards [ae_restrict_of_ae (g.away_from_mismatch ps hR side l hk),ae_restrict_mem (μ:=volume) (domain_closed k t).measurableSet] with x h hx off
    rw [eq] at hx
    apply eq.symm ▸ h hx _
    intro b e i j hreg
    by_contra hn
    have neq : ((b,i):Fin ps.length × Fin J)≠(e,j) := fun he => hn ⟨Prod.ext_iff.mp he |>.1,Prod.ext_iff.mp he |>.2⟩
    exact off ((b,i),(e,j)) (by simpa [E,offRegion,neq] using hreg)
  have h := charge_partition (μ:=volume) (domain k t) C E _ hi hv.1 (fun i => g.diagonalBox_meas ..)
    (fun z => offRegion_meas ..) su uniq herr haway
  simp only [hσ] at h
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hv.2 herr) _).trans h

end PredictiveMemory.CubicExperiment.Calendar.Schedule
