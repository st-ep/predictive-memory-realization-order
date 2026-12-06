import PredictiveMemory.LowerAccessParameters

noncomputable section
open Real Filter
namespace PredictiveMemory.LowerFamily

/-- One choice of component accuracy and signal threshold serves both
unit-vector tests, including the n shared transverse coordinates. -/
def componentAccuracy (n : ℕ) := 1/(8*((n:ℝ)+1)^2)

theorem componentAccuracy_pos (n : ℕ) : 0<componentAccuracy n := by unfold componentAccuracy; positivity

theorem simultaneous_margins (n : ℕ) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, let d : ℝ := indexDim n k
      let e := componentAccuracy n/sqrt (N n k)
      let B := 8*exp (C*d^2*k)
      let κ := exp (-((C+1)*d^2*k))
      0≤e ∧ e*sqrt (N n k)+B*κ < 1 ∧
        e*sqrt ((N n k:ℝ)+n)+B*κ < 1/(2*((n:ℝ)+1)) := by
  let b := (n:ℝ)+1
  have hb : 1≤b := by dsimp [b]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hb0 : 0<b := zero_lt_one.trans_le hb
  let ζ := 1/(8*b^2)
  have hz : 0<ζ := by dsimp [ζ]; positivity
  let μ := 1/(8*b)
  have hμ : 0<μ := by dsimp [μ]; positivity
  filter_upwards [probe_margin n (B:=C) (show 0<μ/8 by positivity)] with k hk
  let s := sqrt (N n k)
  have hN : 0<s := sqrt_pos.mpr (by exact_mod_cast (Fintype.card_pos : 0<N n k))
  have h1 : ζ/s*s=ζ := div_mul_cancel₀ _ hN.ne'
  have h2 : ζ/s*sqrt ((N n k:ℝ)+n) ≤ μ := by
    apply (mul_le_mul_of_nonneg_left (mean_dimension_bound n k) (div_pos hz hN).le).trans_eq
    change ζ/s*(b*s)=μ
    dsimp [ζ,μ]; field_simp
  have hμ' : 2*μ < 1/(2*b) := by dsimp [μ]; field_simp; linarith
  have hζ : ζ ≤ μ := by
    dsimp [ζ,μ]; apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hb hb0.le]
  have hμ1 : 1/(2*b) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  dsimp only at hk ⊢
  change 0≤ζ/s ∧ ζ/s*s+_ < 1 ∧ ζ/s*sqrt ((N n k:ℝ)+n)+_ < 1/(2*b)
  exact ⟨(div_pos hz hN).le,by rw [h1]; nlinarith,by nlinarith⟩

/-- A uniform time margin for all regimes of the local Taylor charts,
including their neighborhoods of the baseline. -/
theorem time_neighborhood (n : ℕ) {c t₀ : ℝ} (hc : 0<c) (ht : 0<t₀) :
    ∀ᶠ k : ℕ in atTop, let η := exp (-(c*(indexDim n k:ℝ)))
      η ≤ 1/4 ∧ ((n:ℝ)+1)*η < 1 ∧ η<t₀ := by
  have htend := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((index_tendsto n).const_mul_atTop hc)))
  have hb : 0<1/((n:ℝ)+1) := by positivity
  filter_upwards [htend.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/4)),
    htend.eventually (eventually_lt_nhds hb),htend.eventually (eventually_lt_nhds ht)] with k h1 h2 h3
  refine ⟨h1.le,?_,h3⟩
  rw [mul_comm]
  exact (lt_div_iff₀ (by positivity : 0<(n:ℝ)+1)).1 h2
end PredictiveMemory.LowerFamily
