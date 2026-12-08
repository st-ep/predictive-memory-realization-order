import PredictiveMemory.BUpperChordWindow

/-! Physical-time estimates for the complex chord path on each restart cell. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

private theorem bounded_primitive_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {y f : ℝ → E} {T : ℝ} (hT : 0 ≤ T) {C : ℝ≥0}
    (hI : IntervalIntegrable f volume 0 T) (hm : ∀ t ∈ Icc (0:ℝ) T, ‖f t‖ ≤ C)
    (he : ∀ t ∈ Icc (0:ℝ) T, y t = y 0 + ∫ s in (0:ℝ)..t, f s) :
    LipschitzOnWith C y (Icc (0:ℝ) T) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  have hsub (t₁ t₂) (h₁ : t₁ ∈ Icc (0:ℝ) T) (h₂ : t₂ ∈ Icc (0:ℝ) T) : IntervalIntegrable f volume t₁ t₂ :=
    hI.mono_set (by rw [uIcc_of_le hT]; exact uIcc_subset_Icc h₁ h₂)
  have e : y s - y t = ∫ x in t..s, f x := by
    have hsum := intervalIntegral.integral_add_adjacent_intervals (hsub _ _ ⟨le_rfl,hT⟩ ht) (hsub _ _ ht hs)
    rw [he _ ht,he _ hs,←hsum]
    abel
  rw [dist_eq_norm,e,Real.dist_eq]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => hm x (uIcc_subset_Icc ht hs (uIoc_subset_uIcc hx))

/-- Energy comparison for a bounded measurable vector velocity. The differential
inequality need only hold on the observed interval. Its primitive equation suffices
for both the a.e. derivative and the absolute continuity of squared deviation. -/
theorem primitive_deviation_barrier {n : ℕ} {w f : ℝ → Upper.CState n} {T R M : ℝ}
    (hT : 0 ≤ T) {C : ℝ≥0} (hI : IntervalIntegrable f volume 0 T)
    (hf : ∀ s ∈ Icc (0:ℝ) T, ‖f s‖ ≤ C) (hw : ∀ s ∈ Icc (0:ℝ) T, ‖w s‖ ≤ R)
    (he : ∀ t ∈ Icc (0:ℝ) T, w t = w 0 + ∫ s in (0:ℝ)..t, f s)
    (hstart : squaredDeviation (w 0) ≤ M)
    (hvel : ∀ t ∈ Ioc (0:ℝ) T, 2*realPair (w t) (f t) ≤ (M-squaredDeviation (w t))/3) :
    squaredDeviation (w T) ≤ M := by
  have hsmooth : ContDiff ℝ 1 (squaredDeviation (n:=n)) := by
    change ContDiff ℝ 1 (fun z : Upper.CState n => ∑ i, ((Complex.reCLM (z i))^2+(Complex.imCLM (z i))^2))
    fun_prop
  obtain ⟨K,hK⟩ := hsmooth.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0:Upper.CState n) R) (isCompact_closedBall _ _)
  have hL := hK.comp (bounded_primitive_lipschitz hT hI hf he)
    (fun s hs => mem_closedBall_zero_iff.mpr (hw s hs))
  refine energy_barrier (e:=fun t => squaredDeviation (w t)) hT ?_ hstart ?_
  · apply LipschitzOnWith.absolutelyContinuousOnInterval (K:=K*C)
    rwa [uIcc_of_le hT]
  · have proj (L : Upper.CState n →L[ℝ] ℝ) : ∀ᵐ t : ℝ, t ∈ Ioc (0:ℝ) T →
        HasDerivAt (fun s => L (w s)) (L (f t)) t := by
      have hIL : IntervalIntegrable (fun t => L (f t)) volume 0 T := ⟨L.integrable_comp hI.1,L.integrable_comp hI.2⟩
      filter_upwards [hIL.ae_hasDerivAt_integral,(volume : Measure ℝ).ae_ne T] with t ht htT htI
      have hmem : t ∈ Ioo (0:ℝ) T := ⟨htI.1,lt_of_le_of_ne htI.2 htT⟩
      have hD := (ht (by simpa [uIcc_of_le hT] using Ioo_subset_Icc_self hmem) 0 (by simp)).const_add (L (w 0))
      apply hD.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with s hs
      have hIs : IntervalIntegrable f volume 0 s := hI.mono_set (by
        rw [uIcc_of_le hs.1.le,uIcc_of_le hT]; exact Icc_subset_Icc_right hs.2.le)
      rw [he s (Ioo_subset_Icc_self hs),map_add,L.intervalIntegral_comp_comm hIs]
    let π (i : Fin n) := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℂ) i
    filter_upwards [ae_all_iff.mpr (fun i => proj (Complex.reCLM.comp (π i))),
      ae_all_iff.mpr (fun i => proj (Complex.imCLM.comp (π i)))] with t h₁ h₂ ht
    have hwD : HasDerivAt w (f t) t := by
      apply hasDerivAt_pi.mpr
      intro i
      have hre := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (h₁ i ht)
      have him := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (h₂ i ht)
      simpa [π,Function.comp_def,Pi.add_def] using hre.add (him.mul_const Complex.I)
    rw [(squaredDeviation_deriv hwD).deriv]
    exact hvel t ht

end PredictiveMemory.Cubic
