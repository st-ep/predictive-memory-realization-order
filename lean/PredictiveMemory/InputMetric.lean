import PredictiveMemory.Model

/-! The fixed-cut integral in the encoder definition is a genuine metric on
the chosen quotient, including the zero-duration cut. -/

noncomputable section
open Set MeasureTheory Filter
open scoped NNReal

namespace PredictiveMemory

/-- Every Lebesgue-a.e. measurable control has a globally measurable representative
into the same closed control cube. This applies also to restricted time measures. -/
theorem exists_rawInput_ae {m : ℕ} {μ : Measure ℝ} {u : ℝ → Control m}
    (h : AEMeasurable u μ) : ∃ v : RawInput m, u =ᵐ[μ] v.val :=
  ⟨⟨h.mk u, h.measurable_mk⟩, h.ae_eq_mk⟩

/-- Allowing representatives on the real line adds no extension condition on a
measurable past or future originally given only on its own time domain. -/
theorem exists_rawInput_on {m : ℕ} {S : Set ℝ} (hS : MeasurableSet S)
    {μ : Measure S} {u : S → Control m} (h : AEMeasurable u μ) :
    ∃ v : RawInput m, u =ᵐ[μ] (fun t : S => v.val t.val) := by
  obtain ⟨v, hv, he⟩ := (MeasurableEmbedding.subtype_coe hS).exists_measurable_extend
    h.measurable_mk (fun _ => ⟨(⟨0, zero_mem_cube m⟩ : Control m)⟩)
  refine ⟨⟨v, hv⟩, h.ae_eq_mk.trans ?_⟩
  exact Eventually.of_forall fun t => (congrFun he t).symm

theorem control_norm_le_one {m : ℕ} (u : Control m) : ‖u.val‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    simpa only [Real.norm_eq_abs] using u.property j

theorem pastDist_integrable {m : ℕ} {T : ℝ≥0} (a b : Past m T) :
    IntegrableOn (fun s => ‖((pastRep a).val s).val - ((pastRep b).val s).val‖)
      (Icc (0 : ℝ) (T : ℝ)) := by
  apply IntegrableOn.of_bound isCompact_Icc.measure_lt_top
    (((measurable_subtype_coe.comp (pastRep a).property).sub
      (measurable_subtype_coe.comp (pastRep b).property)).norm.aestronglyMeasurable) 2
  apply Eventually.of_forall
  intro s
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  apply (norm_sub_le _ _).trans
  simpa only [one_add_one_eq_two] using add_le_add
    (control_norm_le_one ((pastRep a).val s)) (control_norm_le_one ((pastRep b).val s))

theorem pastDist_nonneg {m : ℕ} {T : ℝ≥0} (a b : Past m T) : 0 ≤ pastDist a b :=
  integral_nonneg fun _ => norm_nonneg _

theorem pastDist_comm {m : ℕ} {T : ℝ≥0} (a b : Past m T) : pastDist a b = pastDist b a := by
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => norm_sub_rev _ _

theorem pastDist_triangle {m : ℕ} {T : ℝ≥0} (a b c : Past m T) :
    pastDist a c ≤ pastDist a b + pastDist b c := by
  unfold pastDist
  rw [← integral_add (pastDist_integrable a b) (pastDist_integrable b c)]
  apply integral_mono (pastDist_integrable a c) ((pastDist_integrable a b).add (pastDist_integrable b c))
  exact fun s => norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem pastDist_eq_zero_iff {m : ℕ} {T : ℝ≥0} (a b : Past m T) :
    pastDist a b = 0 ↔ a = b := by
  constructor
  · intro hz
    have he := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) (pastDist_integrable a b)).mp hz
    apply Quotient.out_equiv_out.mp
    change (pastRep a).val =ᵐ[volume.restrict (Icc (0 : ℝ) (T : ℝ))] (pastRep b).val
    filter_upwards [he] with s hs
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hs))
  · rintro rfl
    simp [pastDist]

end PredictiveMemory
