import PredictiveMemory.BUpperPulseCell
import PredictiveMemory.BUpperChordInput
import PredictiveMemory.LowerPulsePhysical

/-! The real traces of the measurable complex-duration pulse chart are
actual dilated input trajectories from any prescribed cube state. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

theorem dilated_displacement {n : ℕ} (U : NormalizedUnit n 1) (u : RawInput 1) (x : Control n) {d : ℝ}
    (hd : 0 ≤ d) (s : unitInterval) : dist (dilatedTrajectory U u x d s.val) x.val ≤ 40*d := by
  have H := dilated_onCell U u x hd
  have e := H.eqn s.val s.property
  rw [dilated_initial] at e
  rw [e,dist_eq_norm,add_sub_cancel_left]
  have hbound (t : ℝ) (ht : t ∈ uIoc (0:ℝ) s.val) :
      ‖d • U.field (dilatedTrajectory U u x d t) (u.val t)‖ ≤ 40*d := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hd,mul_comm 40]
    rw [uIoc_of_le s.property.1] at ht
    exact mul_le_mul_of_nonneg_left ((Upper.field_norm U (dilated_mem U u x hd ht.1.le) _).trans_eq (by norm_num)) hd
  apply (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans
  simpa [abs_of_nonneg s.property.1] using mul_le_of_le_one_right (by positivity : 0 ≤ 40*d) s.property.2

/-- At any parameter where both the duration and the initial value are real,
the complete chart follows the genuine physical input program on [0,1]. -/
theorem pulse_chart_trace {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {n : ℕ} (U : NormalizedUnit n 1) (u : RawInput 1)
    {W : Set V} (hW : IsOpen W) (x : Control n)
    {r ℓ : ℝ} (hr : 0 < r) (hr' : r ≤ 1/16) (hℓ : 0 ≤ ℓ) (hsize : ℓ*120 ≤ r/2)
    (θ : V → ℂ) (hθ : DifferentiableOn ℂ θ W) (hlen : ∀ p ∈ W, ‖θ p‖ ≤ ℓ)
    (init : V → Upper.CState n) (hi : DifferentiableOn ℂ init W)
    (hic : ∀ p ∈ W, dist (init p) (Upper.complexify x.val) ≤ r/2) :
    ∃ Y : V → C(unitInterval,Upper.CState n), (∀ t, DifferentiableOn ℂ (fun p => Y p t) W) ∧
      (∀ p ∈ W, ∀ t : unitInterval, dist (Y p t) (Upper.complexify x.val) ≤ r ∧
        Y p t = init p + ∫ s in (0:ℝ)..t.val, θ p • chordDriver U u u 0 s (Y p (projIcc 0 1 zero_le_one s))) ∧
      ∀ p ∈ W, ∀ (z : Control n) (d : ℝ), 0 ≤ d → θ p = (d:ℂ) → init p = Upper.complexify z.val →
        ∀ t : unitInterval, Y p t = Upper.complexify (dilatedTrajectory U u z d t.val) := by
  obtain ⟨Y,hY,hsol,unique⟩ := normalized_pulse_cell U u hW x hr hr' hℓ hsize θ hθ hlen init hi hic
  refine ⟨Y,hY,hsol,?_⟩
  intro p hp z d hd hθp hinit
  let L := LowerPulse.complexify n
  let X := dilatedTrajectory U u z d
  let Xc : C(unitInterval,Upper.CState n) := ⟨fun t => L (X t.val),
    L.continuous.comp ((dilated_onCell U u z hd).continuousOn.comp_continuous continuous_subtype_val
      (fun t => t.property))⟩
  have hdur : d ≤ ℓ := by simpa only [hθp,Complex.norm_of_nonneg hd] using hlen p hp
  have hx (t : unitInterval) : dist (Xc t) (Upper.complexify x.val) ≤ r := by
    apply (dist_triangle _ (Upper.complexify z.val) _).trans
    have h₁ : dist (Xc t) (Upper.complexify z.val) ≤ 40*d := by
      change dist (Upper.complexify _) (Upper.complexify _) ≤ _
      rw [Upper.complexify_dist]
      exact dilated_displacement U u z hd t
    have h₂ := hic p hp
    rw [hinit] at h₂
    linarith only [h₁,h₂,hdur,hsize,hℓ]
  have hfix : Y p = Xc := unique p hp Xc (fun t => ⟨hx t,by
    have H := dilated_onCell U u z hd
    have eqn := congrArg L (H.eqn t.val t.property)
    change L (X t.val) = _
    rw [dilated_initial,map_add,← L.intervalIntegral_comp_comm (H.integrable.mono_set (by
      rw [uIcc_of_le t.property.1,uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right t.property.2))] at eqn
    rw [eqn,hinit]
    apply congrArg (L z.val + ·)
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.property.1] at hs
    have hm : s ∈ Icc (0:ℝ) 1 := ⟨hs.1,hs.2.trans t.property.2⟩
    dsimp only
    rw [projIcc_of_mem zero_le_one hm,hθp]
    let x' := X s
    have hrw := chordDriver_decompose U u u (0:unitInterval) 0 s (Upper.complexify x')
    have hfield : chordDriver U u u 0 s (Upper.complexify x') = L (U.field x' (u.val s)) := by
      simp only [sub_self,mul_zero,zero_smul,add_zero,chordRaw_same] at hrw
      rw [hrw,complexField_agrees U _ (dilated_mem U u z hd hm.1)]
      rfl
    change L (d • U.field x' (u.val s)) = (d:ℂ) • chordDriver U u u 0 s (Upper.complexify x')
    rw [hfield, L.map_smul,Complex.coe_smul]⟩)
  intro t
  rw [hfix]
  rfl

end PredictiveMemory.Cubic
