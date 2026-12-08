import PredictiveMemory.CubicOrderedScore

/-! Parameter-dependent integration on compact time boxes with measurable
inputs. A compact bound survives each of the four integrations. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped BigOperators Topology
namespace PredictiveMemory.CubicExperiment.PhaseGate

structure Regular {X : Type} [TopologicalSpace X] [MeasurableSpace X] (f : X → ℝ) : Prop where
  meas : Measurable f
  bound : ∀ K : Set X, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, |f x| ≤ C

namespace Regular
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
  [BorelSpace X] [BorelSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y]

theorem of_cont {f : X → ℝ} (h : Continuous f) : Regular f := by
  refine ⟨h.measurable,fun K hK => ?_⟩
  obtain ⟨M,hm⟩ := hK.bddAbove_image h.abs.continuousOn
  exact ⟨max M 0,le_max_right ..,fun x hx => (hm (mem_image_of_mem _ hx)).trans (le_max_left ..)⟩

theorem of_bound {f : X → ℝ} (h : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C) : Regular f :=
  ⟨h,fun _ _ => ⟨C,hC,fun x _ => hb x⟩⟩

theorem comp {f : Y → ℝ} (h : Regular f) {g : X → Y} (hg : Continuous g) : Regular (fun x => f (g x)) := by
  refine ⟨h.meas.comp hg.measurable,fun K hK => ?_⟩
  obtain ⟨C,hC,b⟩ := h.bound (g '' K) (hK.image hg)
  exact ⟨C,hC,fun x hx => b (g x) (mem_image_of_mem _ hx)⟩

theorem mul {f g : X → ℝ} (h : Regular f) (v : Regular g) : Regular (fun x => f x*g x) := by
  refine ⟨h.meas.mul v.meas,fun K hK => ?_⟩
  obtain ⟨C,hC,b⟩ := h.bound K hK
  obtain ⟨D,hD,e⟩ := v.bound K hK
  exact ⟨C*D,mul_nonneg hC hD,fun x hx => (abs_mul ..).le.trans (mul_le_mul (b x hx) (e x hx) (abs_nonneg _) hC)⟩

theorem sub {f g : X → ℝ} (h : Regular f) (v : Regular g) : Regular (fun x => f x-g x) := by
  refine ⟨h.meas.sub v.meas,fun K hK => ?_⟩
  obtain ⟨C,hC,b⟩ := h.bound K hK
  obtain ⟨D,hD,e⟩ := v.bound K hK
  exact ⟨C+D,add_nonneg hC hD,fun x hx => (abs_sub ..).trans (add_le_add (b x hx) (e x hx))⟩

theorem add {f g : X → ℝ} (h : Regular f) (v : Regular g) : Regular (fun x => f x+g x) := by
  refine ⟨h.meas.add v.meas,fun K hK => ?_⟩
  obtain ⟨C,hC,b⟩ := h.bound K hK
  obtain ⟨D,hD,e⟩ := v.bound K hK
  exact ⟨C+D,add_nonneg hC hD,fun x hx => (abs_add_le ..).trans (add_le_add (b x hx) (e x hx))⟩

theorem sum {I : Type} [Fintype I] {f : I → X → ℝ} (h : ∀ i, Regular (f i)) : Regular (fun x => ∑ i, f i x) := by
  refine ⟨Finset.measurable_sum _ (fun i _ => (h i).meas),fun K hK => ?_⟩
  choose C hC hb using fun i => (h i).bound K hK
  exact ⟨∑ i,C i,Finset.sum_nonneg (fun i _ => hC i),fun x hx => (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => hb i x hx)⟩

theorem fiber {μ : Measure Y} [IsFiniteMeasureOnCompacts μ] [SFinite μ]
    {f : X × Y → ℝ} (h : Regular f) {A : Set (X × Y)} (hm : MeasurableSet A)
    (hbox : ∀ K : Set X, IsCompact K → ∃ V : Set Y, IsCompact V ∧ ∀ x ∈ K, ∀ y, (x,y) ∈ A → y ∈ V) :
    Regular (fun x => ∫ y in {y | (x,y) ∈ A}, f (x,y) ∂μ) := by
  have mi (x : X) : MeasurableSet {y | (x,y) ∈ A} := hm.preimage (measurable_const.prodMk measurable_id)
  have id (x : X) : (∫ y in {y | (x,y) ∈ A},f (x,y) ∂μ)=∫ y, A.indicator f (x,y) ∂μ := by
    rw [← integral_indicator (mi x)]; rfl
  refine ⟨(funext id) ▸ (h.meas.indicator hm).stronglyMeasurable.integral_prod_right'.measurable,?_⟩
  intro K hK
  obtain ⟨V,hV,sub⟩ := hbox K hK
  obtain ⟨C,hC,fb⟩ := h.bound (K ×ˢ V) (hK.prod hV)
  refine ⟨C*μ.real V,mul_nonneg hC ENNReal.toReal_nonneg,fun x hx => ?_⟩
  have sv : {y | (x,y) ∈ A} ⊆ V := fun y hy => sub x hx y hy
  have finite := (measure_mono sv).trans_lt (hV.measure_lt_top (μ:=μ))
  apply (norm_setIntegral_le_of_norm_le_const finite (fun y hy => (Real.norm_eq_abs _).trans_le (fb (x,y) ⟨hx,sv hy⟩))).trans
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (hV.measure_ne_top (μ:=μ)) (measure_mono sv)) hC

theorem interval_container {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b) (K : Set X) (hK : IsCompact K) :
    ∃ L H : ℝ, ∀ x ∈ K, L ≤ a x ∧ b x ≤ H := by
  obtain ⟨L,lo⟩ := hK.bddBelow_image ha.continuousOn
  obtain ⟨H,hi⟩ := hK.bddAbove_image hb.continuousOn
  exact ⟨L,H,fun x hx => ⟨lo (mem_image_of_mem _ hx),hi (mem_image_of_mem _ hx)⟩⟩

theorem interval {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b) {f : X × ℝ → ℝ} (h : Regular f) :
    Regular (fun x => ∫ y in a x..b x, f (x,y)) := by
  have term (a b : X → ℝ) (ha : Continuous a) (hb : Continuous b) : Regular (fun x => ∫ y in Ioc (a x) (b x), f (x,y)) := by
    let A : Set (X × ℝ) := {z | a z.1 < z.2 ∧ z.2 ≤ b z.1}
    have hm : MeasurableSet A := (measurableSet_lt (ha.comp continuous_fst).measurable measurable_snd).inter
      (measurableSet_le measurable_snd (hb.comp continuous_fst).measurable)
    apply h.fiber (A:=A) hm
    intro K hK; obtain ⟨L,H,hbox⟩ := interval_container ha hb K hK
    exact ⟨Icc L H,isCompact_Icc,fun x hx y hy => ⟨(hbox x hx).1.trans hy.1.le,hy.2.trans (hbox x hx).2⟩⟩
  exact (term a b ha hb).sub (term b a hb ha)

theorem box {m : ℕ} {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b) {f : X × (Fin m → ℝ) → ℝ} (h : Regular f) :
    Regular (fun x => ∫ y in Icc (fun _ : Fin m => a x) (fun _ => b x), f (x,y)) := by
  let A : Set (X × (Fin m → ℝ)) := {z | (∀ i, a z.1 ≤ z.2 i) ∧ (∀ i, z.2 i ≤ b z.1)}
  have hm : MeasurableSet A := by
    simp only [A,setOf_and,setOf_forall]
    exact (MeasurableSet.iInter fun i => measurableSet_le (ha.comp continuous_fst).measurable ((measurable_pi_apply (X:=fun _ : Fin m => ℝ) i).comp measurable_snd)).inter
      (MeasurableSet.iInter fun i => measurableSet_le ((measurable_pi_apply (X:=fun _ : Fin m => ℝ) i).comp measurable_snd) (hb.comp continuous_fst).measurable)
  apply h.fiber (A:=A) hm
  intro K hK; obtain ⟨L,H,hbox⟩ := interval_container ha hb K hK
  exact ⟨Icc (fun _ => L) (fun _ => H),isCompact_Icc,fun x hx y hy => ⟨fun i => (hbox x hx).1.trans (hy.1 i),fun i => (hy.2 i).trans (hbox x hx).2⟩⟩

theorem ii {f : ℝ → ℝ} (h : Regular f) (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff']
  obtain ⟨C,_,hb⟩ := h.bound (uIcc a b) isCompact_uIcc
  apply (integrableOn_const (C:=C) (by simp : volume (uIcc a b) ≠ ⊤)).mono' h.meas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_uIcc (a:=a) (b:=b))] with x hx
  simpa only [Real.norm_eq_abs] using hb x hx

end Regular
end PredictiveMemory.CubicExperiment.PhaseGate
