import PredictiveMemory.LowerPulseBudget

noncomputable section
open Real Filter
namespace PredictiveMemory.LowerFamily

theorem sign_error_small (n : ℕ) {ζ : ℝ} (hζ : 0<ζ) : ∀ᶠ k : ℕ in atTop,
    exp (-(indexDim n k:ℝ))*sqrt (N n k) ≤ ζ := by
  have ht := ((tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((index_tendsto n).atTop_div_const (by norm_num : (0:ℝ)<2))))).eventually (eventually_le_nhds hζ)
  filter_upwards [ht] with k hk
  let d := indexDim n k
  have hN : (N n k:ℝ)=(2:ℝ)^d := by exact_mod_cast sign_count (Index n k)
  have hs : sqrt (N n k) ≤ exp ((d:ℝ)/2) := by
    apply (sqrt_le_iff).2; constructor
    · exact (exp_pos _).le
    rw [sq,← exp_add,show (d:ℝ)/2+d/2=d by ring,hN,← mul_one (d:ℝ),exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
  apply (mul_le_mul_of_nonneg_left hs (exp_pos _).le).trans
  rw [← exp_add,show -(d:ℝ)+d/2 = -(d/2) by ring]; exact hk

/-- Uniform scalar estimates that turn any common list of selector words
into forward samples. All nodes are at most h, every word has fewer than p
pulses, and the logarithmic cost includes all list weights. -/
theorem experiment_scales (n cw cq : ℕ) (hQ : 0<cq) {r₀ B ζ : ℝ}
    (hr : 0<r₀) (hB : 0≤B) (hζ : 0<ζ) :
    ∃ K₀ : ℝ, 0<K₀ ∧ ∀ K : ℝ, K₀≤K → ∃ C : ℝ, 0<C ∧
    ∀ᶠ k : ℕ in atTop, let d := indexDim n k
      let D := cq*d*k
      let p := D+1
      let h := exp (-(K*d))
      let s := h/p
      let r := r₀/p
      let W := ((k:ℝ)+1)^(cw*d*k)
      0<s ∧ (p:ℝ)*s<r ∧ ∀ q : ℕ, q≤D →
        W*(2^p*(((2/r)^q*B)*(p*s/r)^p/(1-p*s/r)))*sqrt (N n k) ≤ ζ ∧
        W*(2^p*(2/s)^q) ≤ exp (C*(d:ℝ)^2*k) := by
  let a := (4*((n:ℝ)+1))
  let A := 2+(cw:ℝ)*(a+1)
  have ha : 0<a := by dsimp [a]; positivity
  have hA : 1≤A := by dsimp [A]; linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) cw) (by linarith : 0≤a+1)]
  refine ⟨8*(A+1),by linarith,?_⟩
  intro K hK
  have hK0 : 0<K := by linarith
  let C := (K+2*A+2)*((cq:ℝ)+1)
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),sign_error_small n hζ,
    polynomial_le_exp n 2 ((cq:ℝ)*a+1),polynomial_le_exp n 2 (((cq:ℝ)*a+1)/r₀),
    polynomial_le_exp n 0 B] with k hk hsign hpB hri hB'
  let d := indexDim n k
  let D := cq*d*k
  let p := D+1
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast index_pos n k hk
  have hkr : (k:ℝ) ≤ a*d := by dsimp [a,d]; exact_mod_cast k_le_index n k hk
  have hp0 : 0<p := Nat.succ_pos _
  have hp : (p:ℝ) ≤ ((cq:ℝ)*a+1)*(d:ℝ)^2 := by
    dsimp [p,D]; push_cast
    nlinarith [mul_le_mul_of_nonneg_left hkr (show 0≤(cq:ℝ)*d by positivity),one_le_pow₀ (n:=2) hd]
  have he : exp (d:ℝ) ≤ exp (A*d) := exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (α:=ℝ) d)])
  have hri' : (r₀/(p:ℝ))⁻¹ ≤ exp (A*d) := by
    rw [inv_div]; apply le_trans _ (hri.trans he)
    convert (div_le_div_of_nonneg_right hp hr.le) using 1; ring
  have hlog : log ((k:ℝ)+1) ≤ (a+1)*d := (log_le_self (by positivity)).trans (by nlinarith)
  have hdK : d*k ≤ p := by dsimp [p,D]; nlinarith only [Nat.mul_le_mul_right k (Nat.mul_le_mul_right d hQ)]
  have hlogW : ((k:ℝ)+1)^(cw*d*k) ≤ exp (A*d*p) := by
    rw [← exp_log (by positivity : 0<(k:ℝ)+1),← exp_nat_mul]
    apply exp_le_exp.mpr; push_cast
    have hdim : (d:ℝ)*k ≤ p := by exact_mod_cast hdK
    have hq' := mul_le_mul_of_nonneg_left hlog (show 0≤(cw:ℝ)*d*k by positivity)
    have hm := mul_le_mul_of_nonneg_left hdim (show 0≤(cw:ℝ)*(a+1)*d by positivity)
    dsimp only [A]; nlinarith only [hq',hm,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (Nat.cast_nonneg (α:=ℝ) p)]
  have fit (q : ℕ) (hq : q≤D) := pulse_budget (A:=A) (d:=(d:ℝ)) (p:=p) hA hd hp0
    (hq.trans (Nat.le_succ D)) hK (div_pos hr (by exact_mod_cast hp0)) hri' (by positivity) hlogW hB
    ((by simpa using hB' : B≤exp (d:ℝ)).trans he) (hp.trans (hpB.trans he))
  exact ⟨(fit 0 (Nat.zero_le D)).1,(fit 0 (Nat.zero_le D)).2.1,fun q hq =>
    ⟨(mul_le_mul_of_nonneg_right (fit q hq).2.2.1 (sqrt_nonneg _)).trans hsign,by
      apply (fit q hq).2.2.2.trans (exp_le_exp.mpr ?_)
      dsimp [p,D,C]; push_cast
      have hk' : 1≤(k:ℝ) := by exact_mod_cast hk
      have hdk := one_le_mul_of_one_le_of_one_le hd hk'
      nlinarith only [mul_le_mul_of_nonneg_left hdk (show 0≤(K+2*A+2)*d by positivity)]⟩⟩
end PredictiveMemory.LowerFamily
