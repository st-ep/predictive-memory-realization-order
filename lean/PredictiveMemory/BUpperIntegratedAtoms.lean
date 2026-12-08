import PredictiveMemory.BUpperWordExpansion
import PredictiveMemory.BUpperMomentReadout

/-! Positive measures integrated over a recorder simplex. The coefficient
comparison can assume feedback accuracy only strictly before the observation. -/
noncomputable section
open Set MeasureTheory Finset
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

theorem wordMoment_distance (u : RawInput 1) (M N : ℝ → ℝ)
    (hM : ∀ s t, IntervalIntegrable M volume s t) (hN : ∀ s t, IntervalIntegrable N volume s t)
    {a h E : ℝ} (hh : 0 ≤ h) (hE : 0 ≤ E) (hd : ∀ s ∈ Ico a (a+h), |M s-N s| ≤ E)
    (w : List (Fin 3)) (t : ℝ) (ht : t ∈ Icc a (a+h)) (hw : w ≠ [] ∨ t < a+h) :
    |wordMoment u M a w t-wordMoment u N a w t| ≤ h^w.length * E := by
  induction w generalizing t with
  | nil => simpa [wordMoment] using hd t ⟨ht.1,hw.resolve_left (by simp)⟩
  | cons j w ih =>
    let v := fun s => signedLetter j (u.val s)
    let F := fun s => wordMoment u M a w s
    let G := fun s => wordMoment u N a w s
    have hI := with_letter_integrable u j (wordMoment_integrable u hM a w a t)
    have hJ := with_letter_integrable u j (wordMoment_integrable u hN a w a t)
    have he : ∀ᵐ s : ℝ, s ∈ uIoc a t → ‖v s*F s-v s*G s‖ ≤ h^w.length*E := by
      filter_upwards [(volume:Measure ℝ).ae_ne (a+h)] with s hs hst
      rw [uIoc_of_le ht.1] at hst
      have hmem : s ∈ Icc a (a+h) := ⟨hst.1.le,hst.2.trans ht.2⟩
      rw [←mul_sub,norm_mul,Real.norm_eq_abs,abs_of_nonneg (signedLetter_bounds j _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (signedLetter_bounds j _).2).trans
        (ih s hmem (.inr (lt_of_le_of_ne hmem.2 hs)))
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const_ae he
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] at hi
    simp only [wordMoment,←intervalIntegral.integral_sub hI hJ]
    apply hi.trans
    have e := mul_le_mul_of_nonneg_left (show t-a ≤ h by linarith only [ht.2]) (mul_nonneg (pow_nonneg hh w.length) hE)
    exact e.trans_eq (by simp only [List.length_cons,pow_succ]; ring)

def integratedAtoms {N : ℕ} (u : RawInput 1) (μ : ℝ → State N) (a : ℝ) (w : List (Fin 3)) (t : ℝ) : State N :=
  fun k => wordMoment u (fun s => μ s k) a w t

theorem integratedAtoms_nonneg {N : ℕ} (u : RawInput 1) (μ : ℝ → State N) {a h : ℝ}
    (hn : ∀ s ∈ Icc a (a+h), ∀ i, 0 ≤ μ s i) (w : List (Fin 3)) (t : ℝ) (ht : t ∈ Icc a (a+h)) :
    ∀ i, 0 ≤ integratedAtoms u μ a w t i := by
  intro i
  induction w generalizing t with
  | nil => exact hn t ht i
  | cons j w ih =>
    exact intervalIntegral.integral_nonneg ht.1 (fun s hs => mul_nonneg (signedLetter_bounds j _).1
      (ih s ⟨hs.1,hs.2.trans ht.2⟩))

theorem integratedAtoms_mass {N : ℕ} (u : RawInput 1) (μ : ℝ → State N)
    (hμ : ∀ i s t, IntervalIntegrable (fun r => μ r i) volume s t) {a h : ℝ} (hh : 0 ≤ h)
    (hs : ∀ s ∈ Icc a (a+h), ∑ i, μ s i = 1) (w : List (Fin 3)) (t : ℝ) (ht : t ∈ Icc a (a+h)) :
    ∑ i, integratedAtoms u μ a w t i ≤ h^w.length := by
  have h₁ := congrFun (wordMoment_sum u (fun i s => μ s i) hμ a w) t
  have h₂ := wordMoment_congr u (M:=fun s => ∑ i, μ s i) (N:=fun _ => 1) hs w ht
  change ∑ i, wordMoment u (fun s => μ s i) a w t ≤ _
  rw [← h₁,h₂]
  exact (le_abs_self _).trans (wordMoment_bound u hh (fun _ _ => by simp) w t ht)

theorem integratedAtoms_read {N : ℕ} (u : RawInput 1) (μ : ℝ → State N)
    (hμ : ∀ i s t, IntervalIntegrable (fun r => μ r i) volume s t)
    (f : Fin N → ℝ) (a : ℝ) (w : List (Fin 3)) (t : ℝ) :
    wordMoment u (fun s => atomRead (μ s) f) a w t = atomRead (integratedAtoms u μ a w t) f := by
  unfold atomRead
  simp_rw [mul_comm _ (f _)]
  rw [wordMoment_sum u (fun i s => f i*μ s i) (fun i s t => (hμ i s t).const_mul _) a w]
  simp only [wordMoment_scale,integratedAtoms]

theorem integratedAtoms_feature {N D : ℕ} (u : RawInput 1) (μ : ℝ → State N)
    (hμ : ∀ i s t, IntervalIntegrable (fun r => μ r i) volume s t)
    (φ : Fin D → Fin N → ℝ) (a : ℝ) (w : List (Fin 3)) (t : ℝ) (k : Fin D) :
    wordMoment u (fun s => momentTable φ (μ s) k) a w t = momentTable φ (integratedAtoms u μ a w t) k := by
  simpa only [atomRead,momentTable_apply,mul_comm (φ k _)] using integratedAtoms_read u μ hμ (φ k) a w t

end PredictiveMemory.Cubic
