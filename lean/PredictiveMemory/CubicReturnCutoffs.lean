import PredictiveMemory.CubicReturnCosts
noncomputable section
open Real Filter
namespace PredictiveMemory.BPhysical.ReturnBudget
open Asymptotic

def multiplicity (M : ℝ) := ⌈log (attenuation M)⁻¹⌉₊+2

def select (b₁ b₂ t M : ℝ) (N : ℕ) : Indices where
  outer := ceiling b₁ N
  inner := ceiling b₂ N
  cut := ceiling b₂ N
  rateDegree := ceiling t N
  attenuationDegree := multiplicity M*(ceiling b₂ N+1)
  signedDegree := N^4
  rateAccuracy := power t N

theorem selections_valid (b₁ b₂ t M : ℝ) : ∀ᶠ N : ℕ in atTop,(select b₁ b₂ t M N).Valid (horizon N) := by
  filter_upwards [eventually_ge_atTop 1] with N hn
  have n : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have m : 1 ≤ multiplicity M := by unfold multiplicity; omega
  have k := Nat.le_mul_of_pos_left (ceiling b₂ N+1) m
  refine ⟨one_le_pow₀ n, power_nonneg ..,?_,?_,one_le_pow₀ hn,?_⟩
  · change 1 ≤ multiplicity M*(ceiling b₂ N+1); omega
  · change ceiling b₂ N ≤ multiplicity M*(ceiling b₂ N+1); omega
  · dsimp [horizon,select]; push_cast; ring_nf; rfl

theorem band_cost {b₁ b₂ t M : ℝ} (b0 : 0 ≤ b₂) (hM : 1 ≤ M) :
    Price b₂ (fun N => (select b₁ b₂ t M N).bandMass M) := by
  have k := ((Major.ceiling b0).add (Major.const b0 1)).scale (Nat.cast_nonneg (α:=ℝ) (multiplicity M))
  have d : Major b₂ (fun N => ((select b₁ b₂ t M N).attenuationDegree:ℝ)) := by simpa [select] using k
  have bas : 1 ≤ base := by unfold base; linarith only [one_le_exp (by norm_num : (0:ℝ)≤1)]
  have ah := attenuation_bounds hM
  have inv := (one_le_inv₀ ah.1).mpr ah.2.2.1
  exact (const_pow_cost d bas).mul (const_pow_cost (Major.ceiling b0) inv)
    (Eventually.of_forall fun _ => pow_nonneg (zero_le_one.trans inv) _)

theorem band_interpolation_decay {b₁ b₂ t M : ℝ} (hM : 1 ≤ M) :
    Decay b₂ (fun N => (select b₁ b₂ t M N).bandMass M *
      (attenuation M)^((select b₁ b₂ t M N).attenuationDegree+1)) := by
  have ah := attenuation_bounds hM
  let h := attenuation M
  have hp : 0 < h := ah.1
  have base0 : 0 ≤ base := by unfold base; positivity
  have logJ : log h⁻¹+1 ≤ (multiplicity M:ℝ) := by
    dsimp [multiplicity,h]; push_cast; linarith only [Nat.le_ceil (log (attenuation M)⁻¹)]
  refine ⟨1,zero_lt_one,Eventually.of_forall fun N => ?_⟩
  let k := ceiling b₂ N
  let d := multiplicity M*(k+1)
  have id : (select b₁ b₂ t M N).bandMass M*h^(d+1)=(base*h)^d * h⁻¹^k * h := by
    dsimp only [Indices.bandMass,select,d,k,h]; rw [mul_pow,pow_succ]; ring
  change (select b₁ b₂ t M N).bandMass M*h^(d+1) ≤ _
  rw [id]
  have q := pow_le_pow_left₀ (mul_nonneg base0 hp.le) ah.2.2.2 d
  have ih : h⁻¹^k=exp ((k:ℝ)*log h⁻¹) := by rw [exp_nat_mul,exp_log (inv_pos.mpr hp)]
  have v := mul_le_mul_of_nonneg_right q (show 0 ≤ h⁻¹^k by positivity)
  apply (mul_le_of_le_one_right (mul_nonneg (pow_nonneg (mul_nonneg base0 hp.le) _) (by positivity)) ah.2.2.1).trans (v.trans ?_)
  rw [ih,←exp_nat_mul,←exp_add]; apply exp_le_exp.mpr
  have D := mul_le_mul_of_nonneg_right logJ (Nat.cast_nonneg (α:=ℝ) k)
  have J := Nat.cast_nonneg (α:=ℝ) (multiplicity M)
  have low : power b₂ N ≤ (k:ℝ) := Nat.le_ceil _
  dsimp only [d]; push_cast; nlinarith only [D,low,J]

private theorem freq_pos {x : ℝ} (h : 0 ≤ x) : 0 ≤ MaskSpectrum.frequencyCost x := by
  dsimp [MaskSpectrum.frequencyCost]; positivity

theorem rate_costs {γ b₁ b₂ t M : ℝ} (g0 : 0 ≤ γ) (gb : γ < b₁) (bt : b₁ < t) :
    let i := select b₁ b₂ t M
    Price t (fun N => (i N).rateMass (cap γ N) (horizon N)) ∧
    Decay t (fun N => (i N).rateError (cap γ N) (horizon N)) := by
  intro i
  have t0 := g0.trans (gb.trans bt).le
  have r0 := (abs_nonneg _).trans radius_bounds.1.le
  have rc : 0 ≤ MaskSpectrum.frequencyCost (RateWords.yCap radius) := by
    apply freq_pos; exact (show 0 ≤ (2:ℝ) by norm_num).trans (RateWords.cap_two r0 radius_bounds.2)
  have U : Price b₁ (fun N => (i N).rateNorm (cap γ N) (horizon N)) := norm_cost g0 gb rc
  have Upos : ∀ᶠ N : ℕ in atTop, 0 < (i N).rateNorm (cap γ N) (horizon N) := by
    filter_upwards [eventually_ge_atTop 1] with N n
    unfold Indices.rateNorm RateWords.priceU horizon; positivity [show 0 < (N:ℝ) by exact_mod_cast n]
  have du := Major.ceiling t0
  have h := pole_width_bounds
  have H : 0 ≤ log poleWidth⁻¹ := log_nonneg ((one_le_inv₀ h.1).mpr (by linarith only [h.2.1]))
  have B : 0 ≤ log base := log_nonneg (by unfold base; linarith only [one_le_exp (by norm_num : (0:ℝ) ≤ 1)])
  have pay := (((((du.add ((U.log Upos).raise bt)).add (Major.identity t)).add (du.scale H)).add (Major.const t0 2)).scale B).add (du.scale H)
  refine ⟨?_,?_⟩
  · simpa only [Indices.rateMass,i,select,mul_comm (log poleWidth⁻¹),mul_comm (log base)] using pay.exp
  · have er := geom_tail (a:=t) ratio_mem
    have x := er.price_mul U bt (Eventually.of_forall fun _ => pow_nonneg ratio_mem.1 _)
    have dt := (Price.of_major (Major.const (g0.trans gb.le) (1-ratio)⁻¹))
    have z := x.price_mul dt bt (Upos.mono fun N n => mul_nonneg n.le (pow_nonneg ratio_mem.1 _))
    have e : Decay t (fun N => exp (-power t N)) := by simpa using (Decay.of_exp (a:=t) zero_lt_one)
    simpa only [Indices.rateError,div_eq_inv_mul,i,select] using e.add (gb.trans bt |> g0.trans_lt) z

theorem band_norm_cost {γ b₁ b₂ t M : ℝ} (g0 : 0 ≤ γ) (gb : γ < b₁) (hM : 1 ≤ M) :
    Price b₁ (fun N => (select b₁ b₂ t M N).bandNorm (cap γ N) M (horizon N)) :=
  norm_cost g0 gb (freq_pos (by linarith only [hM]))

end PredictiveMemory.BPhysical.ReturnBudget
