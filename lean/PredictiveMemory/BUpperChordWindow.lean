import PredictiveMemory.BUpperChordInput

/-! Picard cell trajectories in physical time, extended constantly beyond each cell. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

private def affineRaw (u : RawInput 1) (ℓ τ : ℝ) : RawInput 1 :=
  ⟨fun s => u.val (ℓ*s+τ),u.property.comp ((measurable_const.mul measurable_id).add measurable_const)⟩

/-- Construct the complex path over a physical time window beginning at `τ`,
including its a.e. generator and its equation at every intermediate time.
The same time change is applied to the two given measurable waveforms. -/
theorem normalized_chord_window {n : ℕ} (U : NormalizedUnit n 1) (a b : RawInput 1)
    {W : Set ℂ} (hW : IsOpen W) (hw : ∀ p ∈ W, ‖p‖ ≤ 2) (x : Control n)
    {r ℓ : ℝ} (hr : 0 < r) (hr' : r ≤ 1/16) (hℓ : 0 < ℓ) (hsize : ℓ*120 ≤ r/2) (τ : ℝ)
    (init : ℂ → Upper.CState n) (hi : DifferentiableOn ℂ init W)
    (hic : ∀ p ∈ W, dist (init p) (Upper.complexify x.val) ≤ r/2) :
    ∃ Y : ℂ → ℝ → Upper.CState n, (∀ t, DifferentiableOn ℂ (fun p => Y p t) W) ∧
      ∀ p ∈ W, Continuous (Y p) ∧ (∀ t, dist (Y p t) (Upper.complexify x.val) ≤ r) ∧
      let F := fun s => chordDriver U a b p (s+τ) (Y p s)
      IntervalIntegrable F volume 0 ℓ ∧ ∀ t ∈ Icc (0:ℝ) ℓ, Y p t = init p + ∫ s in (0:ℝ)..t, F s := by
  let clip := projIcc (0:ℝ) 1 zero_le_one
  obtain ⟨Z,hZ,H⟩ := normalized_chord_cell U (affineRaw a ℓ τ) (affineRaw b ℓ τ) hW hw x hr hr' hℓ.le hsize init hi hic
  let Y (p : ℂ) (s : ℝ) := Z p (clip (s/ℓ))
  refine ⟨Y,fun s => hZ _,fun p hp => ?_⟩
  have hc : Continuous (Y p) := (Z p).continuous.comp (continuous_projIcc.comp (continuous_id.div_const ℓ))
  have hd (t : ℝ) := (H p hp (clip (t/ℓ))).1
  have hmem (t : ℝ) : Y p t ∈ tube n := Upper.ball_subset_tube x.2
    ((hd t).trans_lt (by linarith : r < 1/4))
  let F (s : ℝ) := chordDriver U a b p (s+τ) (Y p s)
  have hrow (j : Fin 2) : Continuous (fun s => chordRow U j (Y p s)) :=
    (chordRow_holo U j).continuousOn.comp_continuous hc hmem
  have hmeas : Measurable F := (hrow 0).measurable.add (((chordSignal_measurable a b p).comp
    (measurable_id.add measurable_const)).smul (hrow 1).measurable)
  have hbound (s : ℝ) : ‖F s‖ ≤ 120 := by
    apply (norm_add_le _ _).trans
    rw [norm_smul]
    linarith only [chordRow_bound U 0 (hmem s),mul_le_mul (chordSignal_bound a b (hw p hp) (s+τ))
      (chordRow_bound U 1 (hmem s)) (norm_nonneg _) (by norm_num : (0:ℝ)≤5)]
  refine ⟨hc,hd,intervalIntegrable_iff.mpr (Integrable.mono' (integrableOn_const (hs:=measure_Ioc_lt_top.ne))
    hmeas.aestronglyMeasurable.restrict (.of_forall hbound)),fun t ht => ?_⟩
  have ht' : t/ℓ ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ht.1 hℓ.le,(div_le_one hℓ).mpr ht.2⟩
  have he := (H p hp (clip (t/ℓ))).2
  have hv : (clip (t/ℓ)).val = t/ℓ := congrArg Subtype.val (projIcc_of_mem zero_le_one ht')
  rw [hv] at he
  apply he.trans
  apply congrArg (init p + ·)
  calc _ = ∫ s in (0:ℝ)..t/ℓ, ℓ • F (ℓ*s) := by
             apply intervalIntegral.integral_congr
             intro s _
             have e : Y p (ℓ*s) = Z p (clip s) := by simp [Y,mul_div_cancel_left₀ _ hℓ.ne']
             simp only [F,e,Complex.coe_smul]; rfl
       _ = ℓ • ∫ s in (0:ℝ)..t/ℓ, F (ℓ*s) := intervalIntegral.integral_smul _ _
       _ = ∫ s in (0:ℝ)..t, F s := by rw [intervalIntegral.smul_integral_comp_mul_left,mul_zero,show ℓ*(t/ℓ)=t by field_simp]

end PredictiveMemory.Cubic
