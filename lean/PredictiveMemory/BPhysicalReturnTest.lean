import PredictiveMemory.BPhysicalReturnMoments

/-! One fixed Newton test on all actual short spans and localized returns.
Unused capacity is filled with zero labels, independently of the history. -/
noncomputable section
open Set MeasureTheory Real Finset Function
namespace PredictiveMemory.BPhysical.ReturnGeometry.Detector
open CubicExperiment

private theorem extend_sum {ι : Type*} [Fintype ι] {K : ℕ} (e : ι ↪ Fin K) (f : ι → ℝ) {p : ℕ} (hp : 0 < p) :
    (∑ i, (extend e f (fun _ => 0) i)^p) = ∑ j, (f j)^p := by
  classical
  let T := (univ : Finset ι).map e
  calc
    _ = ∑ i ∈ T, (extend e f (fun _ => 0) i)^p := by
      symm
      apply sum_subset (subset_univ T)
      intro i _ hi
      rw [extend_apply' _ _ _ (by intro ⟨j,hj⟩; exact hi (mem_map.mpr ⟨j,mem_univ _,hj⟩)),zero_pow hp.ne']
    _ = _ := by simp [T,e.injective.extend_apply]

variable {u : Input 1} {a b L R c : ℝ} (D : Detector L R c)

/-- Suppression on a return at a fixed capacity determined from the longest
span under consideration. There may be any number of uncounted visits. -/
theorem long_test {K : ℕ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 < c)
    (hla : position u a ≤ L) (hlb : position u b ≤ L)
    {δ : ℝ} (hδ : 0 < δ) (hscale : 2*δ ≤ c) (hw : R-L ≤ 2*c*δ)
    (hcap : ⌊(b-a)/(c/4)⌋₊+1 ≤ K) (C₀ : Crossing u a b L R c)
    (hfast : 9*c ≤ velocity u C₀.entry)
    {h V : ℝ → ℝ} (hh : Continuous h) (hs : ∀ x, x ∉ Ioo L R → h x = 0)
    (hm : (∫ s in L..R, h s) = 1) (hV₀ : ∀ v, v ≤ 2*c → V v = 0)
    (hV₁ : ∀ v, 4*c ≤ v → V v = 1) :
    returnTest K (D.moment u h V a b) = 0 := by
  classical
  letI : Fintype (Crossing u a b L R c) := Crossing.fintype ha hc
  let e : Crossing u a b L R c ↪ Fin K :=
    (⟨Crossing.bin hc,Crossing.bin_injective ha hc⟩ : Crossing u a b L R c ↪ Fin _).trans (Fin.castLEEmb hcap)
  let f := fun C : Crossing u a b L R c => D.value u C.entry
  let y := extend e f (fun _ => 0)
  rw [returnTest_from_crossings y _ fun j hj _ => ?_]
  · apply Finset.prod_eq_zero (mem_univ (e C₀))
    simp [y,e.injective.extend_apply,f,D.compulsory C₀ ha hc hfast]
  · rw [show (∑ i, y i^j) = ∑ C, f C^j from extend_sum e f hj]
    exact D.crossing_moments ha hab hc hla hlb hδ hscale hw hh hs hm hV₀ hV₁ hj

theorem short_test (K : ℕ) (hab : a ≤ b) (hoff : ∀ t ∈ Icc a b, position u t < L)
    {h V : ℝ → ℝ} (hs : ∀ x, x ∉ Ioo L R → h x = 0) :
    returnTest K (D.moment u h V a b) = 1 := by
  have eq : D.moment u h V a b = fun _ => 0 := by
    funext p
    unfold moment
    trans ∫ _t in a..b, (0:ℝ)
    · apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hab] at ht
      simp [hs _ (fun hi => (hoff t ht).not_gt hi.1)]
    · simp
  rw [eq,returnTest_empty]

end PredictiveMemory.BPhysical.ReturnGeometry.Detector
