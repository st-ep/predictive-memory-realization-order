import PredictiveMemory.BUpperRecorderError

/-! Exact frozen-target transfers and the residual bound over any number of resets. -/
noncomputable section
open Set Metric MeasureTheory Real
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

/-- The saved summary relaxes to the frozen detailed vector. Its whole
prior discrepancy is charged once with the factor exp(-K), including any
residual from an earlier use of the permanent slot. -/
theorem frozen_summary_copy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Y : ℝ → E} {a b K : ℝ} (hab : a ≤ b) (gate : ℝ → ℝ) (hc : Continuous gate)
    (hunit : (∫ t in a..b, gate t) = 1) (F : E)
    (hY : Upper.OnCell Y (fun t => (K*gate t) • (F-Y t)) a b) :
    dist (Y b) F = exp (-K)*dist (Y a) F := by
  let rate := fun t => K*gate t
  have h : Upper.OnCell Y (fun t => (-rate t) • (Y t - F)) a b :=
    hY.congr_field hab (fun t _ => by simp [rate,neg_smul,←smul_neg])
  have he := Upper.idle_reset hab rate (continuous_const.mul hc) h
  rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _),dist_eq_norm]
  simp [rate,intervalIntegral.integral_const_mul,hunit]

/-- Any same-window error already present in a frozen target is paid once.
Choosing a larger copy gain only changes the starting-register residual. -/
theorem frozen_summary_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Y : ℝ → E} {a b K : ℝ} (hab : a ≤ b) (gate : ℝ → ℝ) (hc : Continuous gate)
    (hunit : (∫ t in a..b, gate t) = 1) (F trueValue : E)
    (hY : Upper.OnCell Y (fun t => (K*gate t) • (F-Y t)) a b) :
    dist (Y b) trueValue ≤ exp (-K)*dist (Y a) F + dist F trueValue :=
  (dist_triangle (Y b) F trueValue).trans_eq (by rw [frozen_summary_copy hab gate hc hunit F hY])

/-- A single fixed gain works through arbitrarily many reuses of a register.
The active-phase growth factor A and additive budget M may depend on the fixed
simulator, while neither can depend on the reset count. -/
theorem repeated_damping {δ M A : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ e : ℕ → ℝ, e 0 ≤ δ →
      (∀ k, e (k+1) ≤ exp (-K)*(A*e k+M)) → ∀ k, e k ≤ δ := by
  let X := (A*δ+M)/δ+1
  have hX : 1 ≤ X := by dsimp [X]; linarith only [div_nonneg (add_nonneg (mul_nonneg hA hδ.le) hM) hδ.le]
  have hX' : 0 < X := zero_lt_one.trans_le hX
  refine ⟨log X,log_nonneg hX,fun e he hs k => ?_⟩
  induction k with
  | zero => exact he
  | succ k ih =>
    apply (hs k).trans
    rw [exp_neg,exp_log hX',inv_mul_eq_div,div_le_iff₀ hX']
    have eq : δ*X = A*δ+M+δ := by dsimp [X]; field_simp
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left ih hA,hδ]

end PredictiveMemory.Cubic
