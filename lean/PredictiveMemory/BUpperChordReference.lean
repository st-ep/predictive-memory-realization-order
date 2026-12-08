import PredictiveMemory.BUpperChordWindow
import PredictiveMemory.LowerPulsePhysical
import PredictiveMemory.UpperChain

/-! The genuine normalized-unit trajectory at a real chord parameter and its exact
physical-time increment on a shifted cell. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

def realChordState {n : ℕ} (U : NormalizedUnit n 1) (a b : RawInput 1) (q : unitInterval) : ℝ → State n :=
  U.trajectory 0 (zero_mem_cube n) (inputOf (chordRaw a b q))

theorem realChordState_mem {n : ℕ} (U : NormalizedUnit n 1) (a b : RawInput 1) (q : unitInterval)
    {t : ℝ} (ht : 0 ≤ t) : realChordState U a b q t ∈ cube n :=
  U.invariant _ _ ⟨t,ht⟩ (by rw [realChordState,U.initial]; exact zero_mem_cube n) (U.solves 0 (zero_mem_cube n) _ _)

theorem realChordState_zero {n : ℕ} (U : NormalizedUnit n 1) (a b : RawInput 1) (q : unitInterval) :
    realChordState U a b q 0 = 0 := U.initial _ _ _

theorem real_unit_increment {n : ℕ} (U : NormalizedUnit n 1) (v : RawInput 1) (x : Control n)
    {τ ℓ : ℝ} (hτ : 0 ≤ τ) (hℓ : 0 ≤ ℓ) :
    let X := U.trajectory x.val x.property (inputOf v)
    let y := fun t => Upper.complexify (X (t+τ))
    let f := fun t => Upper.complexify (U.field (X (t+τ)) (v.val (t+τ)))
    IntervalIntegrable f volume 0 ℓ ∧ ∀ t ∈ Icc (0:ℝ) ℓ,
      y t = y 0 + ∫ s in (0:ℝ)..t, f s := by
  let X := U.trajectory x.val x.property (inputOf v)
  let F (s : ℝ) := U.field (X s) (v.val s)
  let L := LowerPulse.complexify n
  have H (s : ℝ) (hs : 0 ≤ s) : IntervalIntegrable F volume τ (s+τ) ∧
      X (s+τ) = X τ + ∫ t in τ..(s+τ), F t :=
    LowerPulse.raw_increment (w:=v) (U.solves x.val x.property _ ) hτ (le_add_of_nonneg_left hs)
  have hI (s : ℝ) (hs : 0 ≤ s) : IntervalIntegrable (fun t => F (t+τ)) volume 0 s := by
    simpa using (H s hs).1.comp_add_right τ
  refine ⟨⟨L.integrable_comp (hI ℓ hℓ).1,L.integrable_comp (hI ℓ hℓ).2⟩,fun t ht => ?_⟩
  change L (X (t+τ)) = L (X (0+τ)) + ∫ s in (0:ℝ)..t, L (F (s+τ))
  rw [(H t ht.1).2,map_add,L.intervalIntegral_comp_comm (hI t ht.1),intervalIntegral.integral_comp_add_right,zero_add]

theorem real_chord_increment {n : ℕ} (U : NormalizedUnit n 1) (a b : RawInput 1) (q : unitInterval)
    {τ ℓ : ℝ} (hτ : 0 ≤ τ) (hℓ : 0 ≤ ℓ) :
    let X := realChordState U a b q
    let y := fun t => Upper.complexify (X (t+τ))
    let f := fun t => Upper.complexify (U.field (X (t+τ)) ((chordRaw a b q).val (t+τ)))
    IntervalIntegrable f volume 0 ℓ ∧ ∀ t ∈ Icc (0:ℝ) ℓ,
      y t = y 0 + ∫ s in (0:ℝ)..t, f s :=
  real_unit_increment U (chordRaw a b q) ⟨0,zero_mem_cube n⟩ hτ hℓ

theorem norm_complexify {n : ℕ} (x : State n) : ‖Upper.complexify x‖ = ‖x‖ := by
  have h₀ : Upper.complexify (0 : State n) = 0 := by ext; simp [Upper.complexify]
  simpa [h₀] using Upper.complexify_dist x 0

theorem real_chord_speed {n : ℕ} (U : NormalizedUnit n 1) (a b : RawInput 1) (q : unitInterval)
    {τ s : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) :
    dist (Upper.complexify (realChordState U a b q (s+τ))) (Upper.complexify (realChordState U a b q τ)) ≤ 40*s := by
  let X := realChordState U a b q
  have he := (real_chord_increment U a b q hτ hs).2 s ⟨hs,le_rfl⟩
  simp only [zero_add] at he
  rw [he,dist_eq_norm,add_sub_cancel_left]
  have hb t (ht : t ∈ uIoc (0:ℝ) s) : ‖Upper.complexify (U.field (X (t+τ)) ((chordRaw a b q).val (t+τ)))‖ ≤ 40 := by
    rw [uIoc_of_le hs] at ht
    have hmem := realChordState_mem U a b q (add_nonneg ht.1.le hτ)
    have hfd := Upper.field_norm U hmem ((chordRaw a b q).val (t+τ))
    rw [norm_complexify]
    exact hfd.trans_eq (by norm_num)
  simpa [abs_of_nonneg hs] using intervalIntegral.norm_integral_le_of_norm_le_const hb

end PredictiveMemory.Cubic
