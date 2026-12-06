import PredictiveMemory.UpperSlot

noncomputable section
open Real
namespace PredictiveMemory.Upper

/-- Gate widths and reset strength cost no registers. These constants can
depend on the finite readout's modulus and on the register operator. -/
theorem slot_parameters {H δ K I τ : ℝ} (hH : 0<H) (hδ : 0<δ) (hK : 0≤K)
    (hI : 0≤I) (hτ : 0<τ) :
    ∃ σ width scale : ℝ, 0<σ ∧ 0<width ∧ 2*width ≤ δ ∧ 0≤scale ∧
      (σ+K*((I*exp (K*δ))*(2*width))) * exp (K*δ) ≤ τ ∧
      exp (-(scale*H/2))*((I+σ)*exp (K*(2*H))+I) ≤ σ := by
  let E := exp (K*δ)
  let σ := τ/(4*E)
  let B := 1+K*(I*E)
  let w := min (δ/4) (σ/(2*B))
  let V := (I+σ)*exp (K*(2*H))+I
  have hE : 0<E := exp_pos _
  have hσ : 0<σ := div_pos hτ (by positivity)
  have hB : 0<B := by dsimp [B]; positivity
  have hw : 0<w := lt_min (by positivity) (div_pos hσ (by positivity))
  have hV : 0<V := by dsimp [V]; positivity
  let scale := (2/H)*log (1+V/σ)
  have hrat : 1 ≤ 1+V/σ := le_add_of_nonneg_right (div_pos hV hσ).le
  have hsc : 0≤scale := mul_nonneg (by positivity) (log_nonneg hrat)
  refine ⟨σ,w,scale,hσ,hw,by linarith [min_le_left (δ/4) (σ/(2*B))],hsc,?_,?_⟩
  · have h := (le_div_iff₀ (by positivity : 0 < 2*B)).1 (min_le_right (δ/4) (σ/(2*B)))
    have hcoef : K*(I*E)*(2*w) ≤ σ := by dsimp [B] at h; nlinarith
    have heq : σ*(4*E) = τ := div_mul_cancel₀ _ (by positivity)
    change (σ+K*((I*E)*(2*w))) * E ≤ τ
    calc _ ≤ (σ+σ)*E := by apply mul_le_mul_of_nonneg_right _ hE.le; linarith
         _ ≤ τ := by nlinarith [mul_nonneg hσ.le hE.le]
  · have hsc' : scale*H/2 = log (1+V/σ) := by dsimp [scale]; field_simp
    change exp (-(scale*H/2))*V ≤ σ
    rw [hsc',exp_neg,exp_log (zero_lt_one.trans_le hrat),inv_mul_eq_div]
    apply (div_le_iff₀ (zero_lt_one.trans_le hrat)).2
    field_simp
    nlinarith [mul_pos hσ hσ]

end PredictiveMemory.Upper
