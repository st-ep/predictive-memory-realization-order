import PredictiveMemory.BUpperRecorderWords
import PredictiveMemory.UpperGates

/-! Gate and reset residuals through the signed moment registers, at every partial-cell time. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

/-- If the actual source at level zero is the same feedback moment used by
the ideal record, a gated word of length k charges at most k times the entry
residual plus omitted gate time. The estimate allows a measurable waveform
on every cell and also applies to a shortened startup cell. -/
theorem partial_word_error (u : RawInput 1) (moment : ℝ → ℝ) (χ : ℝ → ℝ)
    (Z : List (Fin 3) → ℝ → ℝ) (read : ℝ → ℝ) (hread : LipschitzWith 1 read)
    (hread_fix : ∀ z, |z| ≤ 1 → read z = z) {a h e κ : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1) (he : 0 ≤ e) (hκ : 0 ≤ κ)
    (hχ : Continuous χ) (hg : ∀ s, |χ s| ≤ 1) (hstrip : (∫ s in a..(a+h), |1-χ s|) ≤ κ)
    (hbase : ∀ s t, IntervalIntegrable moment volume s t) (hm : ∀ s ∈ Icc a (a+h), |moment s| ≤ 1)
    (q : ℕ) (hzero : ∀ s ∈ Icc a (a+h), Z [] s = moment s)
    (hstart : ∀ j w, w.length < q → |Z (j::w) a| ≤ e)
    (hsol : ∀ j w, w.length < q → ∀ t ∈ Icc a (a+h),
      IntervalIntegrable (fun s => χ s*(signedLetter j (u.val s)*read (Z w s))) volume a t ∧
      Z (j::w) t = Z (j::w) a + ∫ s in a..t, χ s*(signedLetter j (u.val s)*read (Z w s)))
    (w : List (Fin 3)) (hq : w.length ≤ q) (t : ℝ) (ht : t ∈ Icc a (a+h)) :
    |Z w t - wordMoment u moment a w t| ≤ w.length*(e+κ) := by
  induction w generalizing t with
  | nil => simp [wordMoment,hzero t ht]
  | cons j w ih =>
    have hw : w.length < q := by simpa only [List.length_cons] using hq
    let I := wordMoment u moment a w
    let v := fun s => signedLetter j (u.val s)
    let f := fun s => χ s*(v s*read (Z w s))
    let g := fun s => v s*I s
    let E := (w.length:ℝ)*(e+κ)
    have hE : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) (add_nonneg he hκ)
    have hgI : IntervalIntegrable g volume a t := by
      have hI := wordMoment_integrable u hbase a w a t
      have hv := ((signedLetter_lipschitz j).continuous.measurable.comp u.property).aestronglyMeasurable (μ:=volume)
      constructor <;> apply Integrable.bdd_mul (c:=1) (by first | exact hI.1 | exact hI.2) hv.restrict
        (.of_forall fun s => by change |signedLetter j (u.val s)| ≤ 1; rw [abs_of_nonneg (signedLetter_bounds j _).1]; exact (signedLetter_bounds j _).2)
    have hdiff s (hs : s ∈ Icc a t) : |f s - g s| ≤ E + |1-χ s| := by
      have hmem : s ∈ Icc a (a+h) := ⟨hs.1,hs.2.trans ht.2⟩
      have hval : |I s| ≤ 1 := (wordMoment_bound u hh hm w s hmem).trans (pow_le_one₀ hh hh')
      have hv : |v s| ≤ 1 := by change |signedLetter j (u.val s)| ≤ 1; rw [abs_of_nonneg (signedLetter_bounds j _).1]; exact (signedLetter_bounds j _).2
      have h₁ : |χ s*v s| ≤ 1 := by rw [abs_mul]; exact (mul_le_mul (hg s) hv (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h₂ : |v s * I s| ≤ 1 := by rw [abs_mul]; exact (mul_le_mul hv hval (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hdread : |read (Z w s)-I s| ≤ E := by
        have h := hread.dist_le_mul (Z w s) (I s)
        rw [hread_fix _ hval] at h
        exact (by simpa [Real.dist_eq] using h : |read (Z w s)-I s| ≤ |Z w s-I s|).trans (ih hw.le s hmem)
      rw [show f s-g s = (χ s*v s)*(read (Z w s)-I s)+(χ s-1)*(v s*I s) by dsimp [f,g]; ring]
      apply (abs_add_le ..).trans
      rw [abs_mul (χ s*v s),abs_mul (χ s-1),abs_sub_comm (χ s) 1]
      exact add_le_add ((mul_le_mul h₁ hdread (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
        (mul_le_of_le_one_right (abs_nonneg _) h₂)
    have hs := hsol j w hw t ht
    have hD : IntervalIntegrable (fun s => f s-g s) volume a t := hs.1.sub hgI
    have hc : Continuous (fun s => |1-χ s|) := (continuous_const.sub hχ).abs
    have hmono := intervalIntegral.integral_mono_on ht.1 hD.abs ((continuous_const.add hc).intervalIntegrable a t) hdiff
    have hstrip' := intervalIntegral.integral_mono_interval (μ:=volume) le_rfl ht.1 ht.2
      (.of_forall fun s => abs_nonneg (1-χ s)) (hc.intervalIntegrable a (a+h))
    have hi : |∫ s in a..t, f s-g s| ≤ E+κ := by
      apply (intervalIntegral.abs_integral_le_integral_abs ht.1).trans (hmono.trans _)
      change (∫ s in a..t, E + |1-χ s|) ≤ E+κ
      rw [intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable a t),intervalIntegral.integral_const,smul_eq_mul]
      linarith only [hstrip'.trans hstrip,mul_le_of_le_one_left hE (by linarith only [ht.2,hh'] : t-a ≤ 1)]
    change |Z (j::w) t - ∫ s in a..t, g s| ≤ _
    rw [hs.2,add_sub_assoc,←intervalIntegral.integral_sub hs.1 hgI]
    exact (abs_add_le ..).trans ((add_le_add (hstart j w hw) hi).trans_eq (by simp only [List.length_cons,Nat.cast_add,Nat.cast_one,E]; ring))

end PredictiveMemory.Cubic
