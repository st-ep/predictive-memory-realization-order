import PredictiveMemory.LowerTime
import PredictiveMemory.LowerRadiusBudget

noncomputable section
open Real Filter
namespace PredictiveMemory.LowerFamily
open LowerPulse

theorem mean_dimension_bound (n k : ℕ) :
    sqrt ((N n k:ℝ)+n) ≤ ((n:ℝ)+1)*sqrt (N n k) := by
  have hN : 1≤(N n k:ℝ) := by exact_mod_cast (Fintype.card_pos : 0<N n k)
  have hn := Nat.cast_nonneg (α:=ℝ) n
  apply (sqrt_le_iff).2; constructor
  · positivity
  rw [mul_pow,sq_sqrt (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hN hn,mul_nonneg (sq_nonneg (n:ℝ)) (Nat.cast_nonneg (α:=ℝ) (N n k))]

/-- Strict separation has room for summing approximation errors over joint
coordinates and for the coefficient cost of the selected signed program. -/
theorem probe_margin (n : ℕ) {B μ : ℝ} (hμ : 0<μ) :
    ∀ᶠ k : ℕ in atTop, let d : ℝ := indexDim n k
      exp (B*d^2*k)*exp (-((B+1)*d^2*k)) ≤ μ := by
  have he := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (index_tendsto n))).eventually (eventually_le_nhds hμ)
  filter_upwards [eventually_ge_atTop (1:ℕ),he] with k hk he
  let d : ℝ := indexDim n k
  have hd : 1≤d := by dsimp [d]; exact_mod_cast index_pos n k hk
  have hk' : 1≤(k:ℝ) := by exact_mod_cast hk
  apply le_trans _ he
  dsimp only; rw [← exp_add]; apply exp_le_exp.mpr
  change B*d^2*k + -((B+1)*d^2*k) ≤ -d
  nlinarith [mul_le_mul_of_nonneg_left hk' (sq_nonneg d),mul_le_mul_of_nonneg_left hd (by linarith : 0≤d)]

theorem total_physical_time (n : ℕ) {c K C cℓ D₀ B₀ V : ℝ} (hc : 0<c) (hK : c+6 ≤ K)
    (hC : 0<C) (_hℓ : 0<cℓ) (hℓ1 : cℓ≤1) (hD : 0≤D₀) (hB : 0≤B₀) (hV : 0<V) :
    ∀ᶠ k : ℕ in atTop, let d : ℝ := indexDim n k
      let M := N n k+n
      let κ := exp (-(C*d^2*k))
      let ell := cℓ*κ/sqrt M
      let gainTime := D₀*d*k*exp (-(K*d))
      let T := (testBudget M (κ^2/16) (B₀*M):ℝ)*(gainTime+ell)
      T≤1 ∧ V*T ≤ exp (-(c*d))/2 := by
  have small := schedule_time (c:=c+1) n (by linarith : c+1+5≤K) hC hD hB
  have he := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (index_tendsto n))).eventually
    (eventually_le_nhds (by positivity : 0<1/(2*V)))
  filter_upwards [eventually_ge_atTop (1:ℕ),small,he,(index_tendsto n).eventually_ge_atTop (K/C)]
    with k hk hsmall he hKi
  let d : ℝ := indexDim n k
  let M := N n k+n
  let κ := exp (-(C*d^2*k))
  let h := exp (-(K*d))
  let ell := cℓ*κ/sqrt (M:ℝ)
  let g := D₀*d*k*h
  let T := (testBudget M (κ^2/16) (B₀*M):ℝ)*(g+ell)
  change T ≤ 1 ∧ V*T ≤ exp (-(c*d))/2
  have hd : 1≤d := by dsimp [d]; exact_mod_cast index_pos n k hk
  have hk' : 1≤(k:ℝ) := by exact_mod_cast hk
  have hM1 : 1≤(M:ℝ) := by exact_mod_cast (show 0<M by dsimp [M]; have : 0<N n k := Fintype.card_pos; omega)
  have hsqrt : 1≤sqrt (M:ℝ) := by simpa using sqrt_le_sqrt hM1
  have hκ : 0<κ := exp_pos _
  have hklo : κ≤h := by
    apply exp_le_exp.mpr
    have hcD : K≤d*C := (div_le_iff₀ hC).1 hKi
    nlinarith [mul_le_mul_of_nonneg_right hcD (by linarith : 0≤d),
      mul_le_mul_of_nonneg_left hk' (mul_nonneg hC.le (sq_nonneg d))]
  have hell : ell≤h := by
    apply le_trans _ hklo
    dsimp [ell]; apply (div_le_iff₀ (zero_lt_one.trans_le hsqrt)).2
    nlinarith [mul_le_mul_of_nonneg_right hℓ1 hκ.le,mul_le_mul_of_nonneg_left hsqrt hκ.le]
  have hT : T≤exp (-((c+1)*d)) := by
    apply le_trans _ hsmall
    dsimp only [T]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    dsimp only [g]; nlinarith
  refine ⟨hT.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))),?_⟩
  apply (mul_le_mul_of_nonneg_left hT hV.le).trans
  rw [show -((c+1)*d)=-(c*d)+(-d) by ring,exp_add]
  change exp (-d) ≤ 1/(2*V) at he
  have hprod := (le_div_iff₀ (mul_pos (by norm_num) hV)).1 he
  nlinarith [mul_le_mul_of_nonneg_right hprod (exp_pos (-(c*d))).le]
end PredictiveMemory.LowerFamily
