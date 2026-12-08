import PredictiveMemory.BUpperMovingTransfer

/-! Uniform tracking over a tapered active group, from its first instant
until its final stored value. No clock instant or reset count enters the
gain once the fixed group laws and their time modulus have been chosen. -/
noncomputable section
open Set MeasureTheory Real
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

theorem tracking_strip {a b width K E M ω : ℝ} (hab : a ≤ b)
    (hwidth : 0 < width) (hK : 0 ≤ K) (hE : 0 ≤ E) (hM : 0 ≤ M) (hω : 0 ≤ ω)
    (χ F x : ℝ → ℝ) (hχ : Continuous χ) (hn : ∀ s ∈ Icc a b, 0 ≤ χ s)
    (hF : ContinuousOn F (Icc a b)) (hB : ∀ s ∈ Icc a b, |F s| ≤ M) (hstart : |x a| ≤ M)
    (he : |x a-F a| ≤ E)
    (hmod : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |s-t| ≤ 2*width → |F s-F t| ≤ ω)
    (hmass : ∀ t ∈ Icc a b, a+2*width ≤ t → width ≤ ∫ s in (t-2*width)..t,χ s)
    (hx : ∀ c d, a ≤ c → c ≤ d → d ≤ b → Upper.OnCell x (fun s => (K*χ s)*(F s-x s)) c d)
    (t : ℝ) (ht : t ∈ Icc a b) :
    |x t - F t| ≤ E + 2*ω + exp (-(K*width))*(2*M) := by
  let rate := fun s => K*χ s
  let decay := fun c d => exp (-(∫ s in c..d,rate s))
  have hn' s (hs : s ∈ Icc a b) : 0 ≤ rate s := mul_nonneg hK (hn s hs)
  have dh (c d : ℝ) (hc : a ≤ c) (hcd : c ≤ d) (hd : d ≤ b) : 0 ≤ decay c d ∧ decay c d ≤ 1 := by
    refine ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr ?_)⟩
    exact intervalIntegral.integral_nonneg hcd (fun s hs => hn' s ⟨hc.trans hs.1,hs.2.trans hd⟩)
  have htransfer (c d y B : ℝ) (hc : a ≤ c) (hcd : c ≤ d) (hd : d ≤ b)
      (hval : ∀ s ∈ Icc c d, |F s-y| ≤ B) :
      |x d-y| ≤ decay c d*|x c-y| + (1-decay c d)*B := by
    exact moving_transfer_bound hcd (continuous_const.mul hχ) (fun s hs => hn' s ⟨hc.trans hs.1,hs.2.trans hd⟩)
      (hF.mono (Icc_subset_Icc hc hd)) (hx c d hc hcd hd) y B hval
  have hfixed (s : ℝ) (hs : s ∈ Icc a b) : |x s| ≤ M := by
    have h := htransfer a s 0 M le_rfl hs.1 hs.2 (fun u hu => by simpa only [sub_zero] using hB u ⟨hu.1,hu.2.trans hs.2⟩)
    simp only [sub_zero] at h
    nlinarith only [h,mul_le_mul_of_nonneg_left hstart (dh a s le_rfl hs.1 hs.2).1]
  have initClose : |x a-F t| ≤ E+|F a-F t| := (abs_sub_le _ (F a) _).trans (add_le_add he (le_refl _))
  by_cases hlate : a+2*width ≤ t
  · let c := t-2*width
    have hc : a ≤ c := by dsimp [c]; linarith only [hlate]
    have hct : c ≤ t := by dsimp [c]; linarith only [hwidth]
    have hmem : c ∈ Icc a b := ⟨hc,hct.trans ht.2⟩
    have h := htransfer c t (F t) ω hc hct ht.2 (fun s hs => hmod s ⟨hc.trans hs.1,hs.2.trans ht.2⟩ t ht (by
      rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
      dsimp only [c] at hs
      linarith only [hs.1]))
    have hD : decay c t ≤ exp (-(K*width)) := by
      apply exp_le_exp.mpr
      change -(∫ s in c..t, K*χ s) ≤ _
      rw [intervalIntegral.integral_const_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (hmass t ht hlate) hK)
    have hdiff : |x c-F t| ≤ 2*M := (abs_sub _ _).trans (by linarith only [hfixed c hmem,hB t ht])
    have h₁ := mul_le_mul hD hdiff (abs_nonneg _) (exp_pos _).le
    nlinarith only [h,h₁,hE,hω,mul_nonneg (dh c t hc hct ht.2).1 hω]
  · have h := htransfer a t (F t) ω le_rfl ht.1 ht.2 (fun s hs => hmod s ⟨hs.1,hs.2.trans ht.2⟩ t ht (by
      rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
      linarith only [hs.1,lt_of_not_ge hlate]))
    have h₀ := hmod a (left_mem_Icc.mpr hab) t ht (by rw [abs_of_nonpos (sub_nonpos.mpr ht.1)]; linarith only [lt_of_not_ge hlate])
    have hsmall := mul_le_mul_of_nonneg_left (initClose.trans (add_le_add (le_refl _) h₀)) (dh a t le_rfl ht.1 ht.2).1
    nlinarith only [h,hsmall,mul_le_mul_of_nonneg_right (dh a t le_rfl ht.1 ht.2).2 hE,hω,mul_nonneg (exp_pos (-(K*width))).le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hM)]

end PredictiveMemory.Cubic
