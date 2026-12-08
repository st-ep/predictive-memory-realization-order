import PredictiveMemory.BUpperLibrary
import PredictiveMemory.UpperCell

/-! Positive input letters and the ideal detailed records used on a partial cell. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

/-- `0` selects elapsed time. The other letters are the positive and negative
parts of the scalar arriving input. -/
def signedLetter (j : Fin 3) (u : Control 1) : ℝ :=
  if j = 0 then 1 else if j = 1 then max (u.val 0) 0 else max (-(u.val 0)) 0

theorem signedLetter_lipschitz (j : Fin 3) : LipschitzWith 1 (signedLetter j) := by
  have hel : LipschitzWith 1 (fun u : Control 1 => u.val 0) :=
    (LipschitzWith.eval (α:=fun _ : Fin 1 => ℝ) 0).restrict _
  change LipschitzWith 1 (fun u => signedLetter j u)
  by_cases h₀ : j=0
  · simpa [signedLetter,h₀] using (LipschitzWith.const (α:=Control 1) (1:ℝ)).weaken (by norm_num : (0:ℝ≥0) ≤ 1)
  · by_cases h₁ : j=1
    · simpa only [signedLetter,if_neg h₀,if_pos h₁] using hel.max_const 0
    · simpa only [signedLetter,if_neg h₀,if_neg h₁] using hel.neg.max_const 0

theorem signedLetter_bounds (j : Fin 3) (u : Control 1) : 0 ≤ signedLetter j u ∧ signedLetter j u ≤ 1 := by
  have hu := abs_le.mp (u.property 0)
  unfold signedLetter
  split_ifs <;> constructor <;> first | positivity | apply max_le <;> linarith | norm_num

theorem signedLetter_difference (u : Control 1) : signedLetter 1 u - signedLetter 2 u = u.val 0 := by
  simp only [signedLetter]; norm_num; rcases le_total 0 (u.val 0) with h | h <;> simp [h,neg_nonpos.mpr,neg_nonneg.mpr]

/-- The head of the list is the latest letter. The empty suffix is the
feedback moment at the earliest time. That moment is evaluated from the
actual simulator when these ideal records are used for comparison. -/
def wordMoment (u : RawInput 1) (moment : ℝ → ℝ) (a : ℝ) : List (Fin 3) → ℝ → ℝ
  | [] => moment
  | j::w => fun t => ∫ s in a..t, signedLetter j (u.val s) * wordMoment u moment a w s

theorem wordMoment_integrable (u : RawInput 1) {moment : ℝ → ℝ}
    (hbase : ∀ s t, IntervalIntegrable moment volume s t) (a : ℝ) (w : List (Fin 3)) :
    ∀ s t, IntervalIntegrable (wordMoment u moment a w) volume s t := by
  induction w with
  | nil => exact hbase
  | cons j w ih =>
    have hi (s t : ℝ) : IntervalIntegrable (fun v => signedLetter j (u.val v)*wordMoment u moment a w v) volume s t := by
      have hm := ((signedLetter_lipschitz j).continuous.measurable.comp u.property).aestronglyMeasurable (μ:=volume)
      have hbound : ∀ᵐ v : ℝ, ‖signedLetter j (u.val v)‖ ≤ 1 := .of_forall fun v => by
        rw [Real.norm_eq_abs,abs_of_nonneg (signedLetter_bounds j _).1]; exact (signedLetter_bounds j _).2
      constructor <;> apply Integrable.bdd_mul (c:=1) (by first | exact (ih s t).1 | exact (ih s t).2) hm.restrict (ae_restrict_of_ae hbound)
    exact (intervalIntegral.continuous_primitive hi a).intervalIntegrable

/-- Each complete or partial order-k record costs at most h^k on a cell
of length h. This bound is independent of the measurable waveform and of
how the bounded feedback moment varies. -/
theorem wordMoment_bound (u : RawInput 1) {moment : ℝ → ℝ} {a h : ℝ} (hh : 0 ≤ h)
    (hm : ∀ s ∈ Icc a (a+h), |moment s| ≤ 1) (w : List (Fin 3)) :
    ∀ s ∈ Icc a (a+h), |wordMoment u moment a w s| ≤ h^w.length := by
  induction w with
  | nil => simpa [wordMoment] using hm
  | cons j w ih =>
    intro s hs
    have hb (t : ℝ) (ht : t ∈ uIoc a s) : ‖signedLetter j (u.val t)*wordMoment u moment a w t‖ ≤ h^w.length := by
      rw [uIoc_of_le hs.1] at ht
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (signedLetter_bounds j _).1]
      exact (mul_le_mul (signedLetter_bounds j _).2 (ih t ⟨ht.1.le,ht.2.trans hs.2⟩) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1)] at hi
    simpa only [wordMoment,List.length_cons,pow_succ,Real.norm_eq_abs] using
      hi.trans (mul_le_mul_of_nonneg_left (by linarith only [hs.2] : s-a ≤ h) (pow_nonneg hh _))

end PredictiveMemory.Cubic
