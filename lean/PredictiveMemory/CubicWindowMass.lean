import PredictiveMemory.CubicLabelWindow

/-! Sum the label mass over the whole past through an exponentially
weighted window. The geometric sum is uniform in the present time. -/
noncomputable section
open MeasureTheory Set Real
namespace PredictiveMemory.CubicExperiment

theorem discounted_window_mass_of_int {f : ℝ → ℝ} (hf : ∀ a b, IntervalIntegrable f volume a b) (hf0 : ∀ x, 0 ≤ f x)
    {τ rate M : ℝ} (hτ : 0 < τ) (hrate : 0 < rate) (hM : 0 ≤ M)
    (window : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b-a ≤ τ → (∫ x in a..b, f x) ≤ M)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in (0:ℝ)..t, exp (-rate*(t-x))*f x) ≤ M/(1-exp (-rate*τ)) := by
  let d := exp (-rate*τ)
  have hd : 0 < d := exp_pos _
  have hd1 : d < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hrate) hτ)
  let C := M/(1-d)
  have hC : C*(1-d)=M := div_mul_cancel₀ _ (sub_ne_zero.mpr hd1.ne')
  have hC0 : 0 ≤ C := div_nonneg hM (sub_nonneg.mpr hd1.le)
  let F := fun y x : ℝ => exp (-rate*(y-x))*f x
  have hi (y a b : ℝ) : IntervalIntegrable (F y) volume a b := by
    exact (hf a b).continuousOn_mul (g := fun x => exp (-rate*(y-x))) (by fun_prop)
  have ending (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hba : b-a ≤ τ) :
      (∫ x in a..b, F b x) ≤ M := by
    apply (intervalIntegral.integral_mono_on hab (hi ..) (hf ..) _).trans (window a b ha hab hba)
    intro x hx
    exact mul_le_of_le_one_left (hf0 x) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate.le) (sub_nonneg.mpr hx.2)))
  have hist (b : ℝ) : (∫ x in (0:ℝ)..b-τ, F b x) = d*(∫ x in (0:ℝ)..b-τ, F (b-τ) x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [F,d]
    rw [← mul_assoc,← exp_add]
    congr 2
    ring
  have step (n : ℕ) : ∀ b : ℝ, 0 ≤ b → b ≤ n*τ → (∫ x in (0:ℝ)..b, F b x) ≤ C := by
    induction n with
    | zero =>
      intro b hb h
      have he : b = 0 := by simpa using le_antisymm (by simpa using h) hb
      simpa [he] using hC0
    | succ n ih =>
      intro b hb h
      by_cases short : b ≤ τ
      · apply (ending 0 b le_rfl hb (by simpa using short)).trans
        nlinarith [mul_nonneg hC0 hd.le]
      · have ht' : 0 ≤ b-τ := by linarith
        have hn : b-τ ≤ n*τ := by push_cast at h; linarith
        rw [← intervalIntegral.integral_add_adjacent_intervals (hi b 0 (b-τ)) (hi b (b-τ) b),hist]
        apply (add_le_add (mul_le_mul_of_nonneg_left (ih _ ht' hn) hd.le)
          (ending _ _ ht' (by linarith) (by linarith))).trans
        linarith only [hC]
  obtain ⟨n,hn⟩ := exists_nat_ge (t/τ)
  exact step n t ht ((div_le_iff₀ hτ).mp hn)

theorem discounted_window_mass {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    {τ rate M : ℝ} (hτ : 0 < τ) (hrate : 0 < rate) (hM : 0 ≤ M)
    (window : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b-a ≤ τ → (∫ x in a..b, f x) ≤ M)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in (0:ℝ)..t, exp (-rate*(t-x))*f x) ≤ M/(1-exp (-rate*τ)) :=
  discounted_window_mass_of_int (fun a b => hf.intervalIntegrable a b) hf0 hτ hrate hM window ht

end PredictiveMemory.CubicExperiment
