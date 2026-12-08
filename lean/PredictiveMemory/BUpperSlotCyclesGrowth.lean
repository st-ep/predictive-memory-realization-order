import PredictiveMemory.BUpperSlotCycles

/-! Uniform growth between erases without a factor depending on the erase
gain. The damping is applied to the actual scalar value, even outside the
clipped lookup box. -/
noncomputable section
open Set Metric MeasureTheory Real
open scoped NNReal Topology
namespace PredictiveMemory.Cubic.WordPath

private theorem growth_above {x f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (H : Upper.OnCell x f a b) (hf : ∀ s ∈ Icc a b, 0 ≤ x s → f s ≤ C) :
    x b ≤ |x a|+C*(b-a) := by
  let v := fun t : ℝ => |x a|+C*(t-a)
  let S := {t ∈ Icc a b | x t ≤ v t}
  have hsub : S ⊆ Icc a b := fun _ h => h.1
  have hc : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le H.continuousOn (show Continuous v by dsimp [v]; fun_prop).continuousOn) hsub
  have hmem : a ∈ S := ⟨left_mem_Icc.mpr hab,by simpa [v] using le_abs_self (x a)⟩
  obtain ⟨c,hc0,hmax⟩ := hc.exists_isGreatest ⟨a,hmem⟩
  have hc' := hsub hc0
  have hi (l : ℝ) (hl : l ∈ Icc a b) : IntervalIntegrable f volume l b := H.integrable.mono_set (by
    rw [uIcc_of_le hl.2,uIcc_of_le hab]; exact Icc_subset_Icc_left hl.1)
  have hac : IntervalIntegrable f volume a c := H.integrable.mono_set (by
    rw [uIcc_of_le hc'.1,uIcc_of_le hab]; exact Icc_subset_Icc_right hc'.2)
  have hmono : (∫ t in c..b, f t) ≤ C*(b-c) := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo hc'.2 (hi c hc') (g:=fun _ => C) intervalIntegrable_const (by
      intro t ht
      have hmem' : t ∈ Icc a b := ⟨hc'.1.trans ht.1.le,ht.2.le⟩
      apply hf t hmem'
      have hgt : v t < x t := lt_of_not_ge fun hh => (not_le_of_gt ht.1) (hmax ⟨hmem',hh⟩)
      exact (add_nonneg (abs_nonneg _) (mul_nonneg hC (sub_nonneg.mpr hmem'.1))).trans hgt.le)
    simpa [mul_comm] using h
  have hadd := intervalIntegral.integral_add_adjacent_intervals hac (hi c hc')
  have hb := H.eqn b (right_mem_Icc.mpr hab)
  have hstart : x c ≤ |x a|+C*(c-a) := hc0.2
  linarith only [hstart,hmono,hadd,hb,H.eqn c hc']

/-- Nonnegative damping cannot increase the absolute size of a stored
coordinate beyond the additive contribution of its bounded forcing. This
estimate is independent of the size and number of damping pulses. -/
theorem damped_growth {x f d : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (H : Upper.OnCell x (fun s => f s-d s*x s) a b)
    (hf : ∀ s ∈ Icc a b, |f s| ≤ C ∧ 0 ≤ d s) :
    |x b| ≤ |x a|+C*(b-a) := by
  have hn : Upper.OnCell (fun t => -x t) (fun t => -(f t-d t*x t)) a b := by
    refine ⟨H.continuousOn.neg,H.integrable.neg,fun s hs => ?_⟩
    rw [intervalIntegral.integral_neg,H.eqn s hs]; ring
  refine abs_le.mpr ⟨?_,growth_above hab hC H (fun s hs hxs => ?_)⟩
  · have h := growth_above hab hC hn (fun s hs hxs => by
      have hb := hf s hs
      linarith only [(abs_le.mp hb.1).1,mul_nonpos_of_nonneg_of_nonpos hb.2 (by linarith only [hxs] : x s ≤ 0)])
    simp only [abs_neg] at h
    linarith
  · exact (sub_le_self _ (mul_nonneg (hf s hs).2 hxs)).trans ((le_abs_self _).trans (hf s hs).1)

variable {q B D h : ℕ} {phase : ℝ → Control h} {R : ℝ}
  {gate decay : Control h → State (registerCount q B D)}
  {mom : Control h × State (registerCount q B D) → State D}
  {summary : Control h × State (registerCount q B D) → State (registerCount q B D)}
  {u : Input 1} {z₀ : State (registerCount q B D)} {T : ℝ≥0} {X : ℝ → State (registerCount q B D)}
  (hx : WordPath phase R gate decay mom summary u z₀ T X)

include hx in
theorem row_growth (i : Fin (registerCount q B D)) {a b C : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hC : 0 ≤ C)
    (hf : ∀ s ∈ Icc a b, |wordForcing gate mom summary (phase s,clipRegister R (X s),(inputRep u).val s) i| ≤ C ∧
      0 ≤ decay (phase s) i) :
    |X b i| ≤ |X a i|+C*(b-a) :=
  damped_growth hab hC (onCell_coord i (Upper.onCell_of_path hx ha hab hb)) hf

end PredictiveMemory.Cubic.WordPath
