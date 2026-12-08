import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! Finite positive quadrature of the real Fourier bell on a bounded
frequency interval. It gives one set of nodes and weights for every real
spatial displacement, with the mesh error proportional to its magnitude. -/

noncomputable section
open Set Real MeasureTheory Filter
open scoped BigOperators
namespace PredictiveMemory.BPhysical

theorem bell_quadrature {l r : ℝ} (hlr : l ≤ r)
    (μ : Measure (Icc l r)) [IsProbabilityMeasure μ] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (z w : Fin (k+1) → ℝ), k = ⌊(r-l)/δ⌋₊ ∧
      (∀ i, z i ∈ Icc l r) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ x : ℝ, |(∫ ω, cos (x*ω.val) ∂μ) - ∑ i, w i*cos (x*z i)| ≤ |x| * δ := by
  classical
  let k := ⌊(r-l)/δ⌋₊
  let z (i : Fin (k+1)) := l+i.val*δ
  let cell (ω : Icc l r) : Fin (k+1) :=
    ⟨⌊(ω.val-l)/δ⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [ω.property.2]) hδ.le))⟩
  have hcell : Measurable cell := by
    apply measurable_to_countable'
    intro i
    let q := fun ω : Icc l r => ⌊(ω.val-l)/δ⌋₊
    have hq : Measurable q := by unfold q; fun_prop
    have heq : cell ⁻¹' {i} = q ⁻¹' {i.val} := by
      ext ω
      simp [Fin.ext_iff,cell,q]
    rw [heq]
    exact hq (measurableSet_singleton _)
  let ν := μ.map cell
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hcell.aemeasurable
  let w := fun i : Fin (k+1) => ν.real {i}
  have hnodes (i : Fin (k+1)) : z i ∈ Icc l r := by
    have hi : (i.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hk : (k : ℝ) ≤ (r-l)/δ := Nat.floor_le (div_nonneg (sub_nonneg.mpr hlr) hδ.le)
    exact ⟨le_add_of_nonneg_right (by positivity),by linarith [(le_div_iff₀ hδ).mp (hi.trans hk)]⟩
  have hnear (ω : Icc l r) : |ω.val - z (cell ω)| ≤ δ := by
    have hv : 0 ≤ (ω.val-l)/δ := div_nonneg (sub_nonneg.mpr ω.property.1) hδ.le
    have hl := (le_div_iff₀ hδ).mp (Nat.floor_le hv)
    have hr := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((ω.val-l)/δ))
    change |ω.val - (l+↑⌊(ω.val-l)/δ⌋₊ * δ)| ≤ δ
    rw [abs_of_nonneg (by linarith)]
    linarith
  refine ⟨k,z,w,rfl,hnodes,fun _ => ENNReal.toReal_nonneg,?_,?_⟩
  · have h := sum_measureReal_singleton (μ:=ν) (Finset.univ : Finset (Fin (k+1)))
    simpa only [Finset.coe_univ,probReal_univ] using h
  · intro x
    let f : Icc l r → ℝ := fun ω => cos (x*ω.val)
    let g : Fin (k+1) → ℝ := fun i => cos (x*z i)
    have hgm : Measurable g := measurable_of_finite _
    have hfi : Integrable f μ := Integrable.of_bound (by unfold f; fun_prop) 1
      (.of_forall (fun ω => by simpa [f,Real.norm_eq_abs] using abs_cos_le_one (x*ω.val)))
    have hgi : Integrable g ν := Integrable.of_bound hgm.aestronglyMeasurable 1
      (.of_forall (fun i => by simpa [g,Real.norm_eq_abs] using abs_cos_le_one (x*z i)))
    have hgic : Integrable (g ∘ cell) μ := (integrable_map_measure hgm.aestronglyMeasurable hcell.aemeasurable).mp hgi
    have heq : (∫ ω, (g ∘ cell) ω ∂μ) = ∑ i, w i*cos (x*z i) := calc
      _ = ∫ i, g i ∂ν := (integral_map hcell.aemeasurable hgm.aestronglyMeasurable).symm
      _ = _ := by simpa [w,g] using integral_fintype g hgi
    rw [← heq]
    change |(∫ ω,f ω ∂μ) - ∫ ω,(g ∘ cell) ω ∂μ| ≤ _
    rw [← integral_sub hfi hgic]
    have hpoint (ω : Icc l r) : ‖f ω - (g ∘ cell) ω‖ ≤ |x| * δ := by
      rw [Real.norm_eq_abs]
      exact (abs_cos_sub_cos_le _ _).trans (by
        rw [← mul_sub,abs_mul]; exact mul_le_mul_of_nonneg_left (hnear ω) (abs_nonneg x))
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ:=μ) (Eventually.of_forall hpoint)

end PredictiveMemory.BPhysical
