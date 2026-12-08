import PredictiveMemory.BUpperCoarseRemainder

/-! Positive finite quadrature for the earliest time of a coarse simplex
word. The weights of a normalized fixed program are independent of physical
duration and of every measured future. -/
noncomputable section
open Set MeasureTheory Finset Metric
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

theorem finite_time_grid {κ : ℝ} (hκ : 0 < κ) :
    ∃ (K : ℕ) (tick : Fin K → unitInterval) (p : ℝ → State K), LocallyLipschitz p ∧
      (∀ s i, 0 ≤ p s i) ∧ (∀ s, ∑ i, p s i = 1) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ i, 0 < p s i → |s-(tick i).val| ≤ κ := by
  let d := κ/8
  have hd : 0 < d := by dsimp [d]; positivity
  let emb (s : ℝ) : State 1 := fun _ => s
  have hdist s t : dist (emb s) (emb t) = |s-t| := by
    apply le_antisymm ((dist_pi_le_iff (abs_nonneg _)).mpr (fun _ => le_rfl))
    exact dist_le_pi_dist (emb s) (emb t) 0
  have hbound (s : unitInterval) : dist (emb s.val) (emb 0) ≤ 1 := by rw [hdist,sub_zero,abs_of_nonneg s.2.1]; exact s.2.2
  obtain ⟨K,hK,tick,hnet⟩ := finite_samples (fun s : unitInterval => emb s.val) (emb 0) hbound hd
  let node := fun i => emb (tick i).val
  let root : Fin K := ⟨0,hK⟩
  let p := lookup node root d ∘ emb
  have hemb : LipschitzWith 1 emb := LipschitzWith.of_dist_le_mul (fun s t => by simp [hdist,Real.dist_eq])
  refine ⟨K,tick,p,(lookup_regular node root hd).comp hemb.locallyLipschitz,fun s => lookup_nonneg node root hd _,
    fun s => lookup_sum node root hd _,fun s hs i hi => ?_⟩
  obtain ⟨j,hj⟩ := hnet ⟨s,hs⟩
  have h := lookup_support node root hd (emb s) ⟨j,hj.le.trans (by linarith)⟩ i hi
  simpa only [node,hdist,show 8*d=κ by dsimp [d]; ring] using h.le

theorem coarse_time_quadrature {κ : ℝ} (hκ : 0 < κ) :
    ∃ (K : ℕ) (tick : Fin K → unitInterval), ∀ (u : RawInput 1) (w : List (Fin 3)), w ≠ [] →
      ∃ b : State K, (∀ i, 0 ≤ b i) ∧ ∑ i, b i ≤ 1 ∧ ∀ (f : ℝ → ℝ) (C : ℝ≥0), LipschitzWith C f →
        |wordMoment u f 0 w 1 - atomRead b (fun i => f (tick i).val)| ≤ C*κ := by
  obtain ⟨K,tick,p,hp,hpos,hsum,hsupp⟩ := finite_time_grid hκ
  have hI (i : Fin K) a b : IntervalIntegrable (fun s => p s i) volume a b :=
    ((continuous_apply i).comp hp.continuous).intervalIntegrable a b
  refine ⟨K,tick,fun u w hw => ⟨integratedAtoms u p 0 w 1,
    integratedAtoms_nonneg u p (a:=0) (h:=1) (fun s _ => hpos s) w 1 (by simp),?_,?_⟩⟩
  · simpa using integratedAtoms_mass u p hI (a:=0) (h:=1) zero_le_one (fun s _ => hsum s) w 1 (by simp)
  · intro f C hf
    let F := fun i => f (tick i).val
    have hav : Continuous (fun s => atomRead (p s) F) := by
      unfold atomRead
      exact continuous_finset_sum _ fun i _ => ((continuous_apply i).comp hp.continuous).mul continuous_const
    have hpoint (s : ℝ) (h : s ∈ Ico (0:ℝ) (0+1)) : |f s-atomRead (p s) F| ≤ C*κ := by
      have he : f s = ∑ i, p s i * f s := by rw [←Finset.sum_mul,hsum,one_mul]
      unfold atomRead
      nth_rw 1 [he]
      rw [←Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs ..).trans
      calc
        _ ≤ ∑ i, p s i*(C*κ) := by
              apply Finset.sum_le_sum
              intro i _
              rw [←mul_sub,abs_mul,abs_of_nonneg (hpos s i)]
              rcases (hpos s i).eq_or_lt with hi|hi
              · simp [←hi]
              · apply mul_le_mul_of_nonneg_left _ (hpos s i)
                exact (hf.dist_le_mul s (tick i).val).trans (mul_le_mul_of_nonneg_left
                  (hsupp s (by simpa using Ico_subset_Icc_self h) i hi) C.2)
        _ = _ := by rw [←Finset.sum_mul,hsum,one_mul]
    rw [←integratedAtoms_read u p hI F 0 w 1]
    simpa using wordMoment_distance u f _ hf.continuous.intervalIntegrable hav.intervalIntegrable
      zero_le_one (mul_nonneg C.2 hκ.le) hpoint w 1 (by simp) (.inl hw)

end PredictiveMemory.Cubic
