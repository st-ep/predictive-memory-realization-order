import PredictiveMemory.BUpperAnalyticSampler
import PredictiveMemory.BUpperChordDecoder

/-! Degree selection for fixed-order signed forward samplers. -/
noncomputable section
open Set Filter Metric Real Finset
open scoped Topology
namespace PredictiveMemory.Cubic

/-- The chosen probes and coefficients are independent of the analytic
observable. For fixed derivative order, all sufficiently large digit budgets
give error exp(-L)/64 with total signed mass at most C L^(2k). -/
theorem forward_sampling_budget (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∃ (N : ℕ) (t w : ℕ → ℝ),
      (∀ i, t i ∈ Icc (0:ℝ) (1/2)) ∧ (∑ i ∈ range N, |w i|) ≤ C*L^(2*k) ∧
      ∀ f : ℂ → ℂ, DiffContOnCl ℂ f (ball 0 1) → (∀ z ∈ sphere (0:ℂ) 1, ‖f z‖ ≤ 20) →
        ‖iteratedDeriv k f 0 - ∑ i ∈ range N, (w i:ℂ)*f (t i)‖ ≤ exp (-L)/64 := by
  obtain ⟨A,hA,hdegree⟩ := moment_degrees
  let A' := 2*A+(k:ℝ)+1
  let C := (4*A'^2)^k
  have hC : 0 < C := by dsimp [C,A']; positivity
  refine ⟨C,hC,?_⟩
  have htend := (tendsto_pow_mul_exp_neg_atTop_nhds_zero (2*k)).const_mul C
  have hsmall : ∀ᶠ L : ℝ in atTop, C*(L^(2*k)*exp (-L)) < 1 := by
    apply htend.eventually_lt_const
    simp
  filter_upwards [eventually_ge_atTop (1:ℝ),hsmall] with L hL hsmall
  obtain ⟨d,hd,hD⟩ := hdegree (2*L) (by linarith)
  obtain ⟨t,w,ht,hw,hf⟩ := forward_analytic_sampler (d+k) k (by omega)
  have hb : ((d+k:ℕ):ℝ) ≤ A'*L := by
    push_cast
    dsimp only [A']
    nlinarith only [hd,mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℝ) k),hL]
  have hbudget : (4*((d+k:ℕ):ℝ)^2)^k ≤ C*L^(2*k) := by
    calc _ ≤ (4*(A'*L)^2)^k := by gcongr
         _ = _ := by dsimp [C]; rw [mul_pow A' L,← mul_assoc,mul_pow,← pow_mul]
  refine ⟨d+k+1,t,w,ht,hw.trans hbudget,fun f hF hnorm => ?_⟩
  have htail : 40*(1/2:ℝ)^(d+k+1) ≤ exp (-(2*L))/64 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : d ≤ d+k+1)) (by norm_num)).trans hD
  apply (hf f hF hnorm).trans ((mul_le_mul hbudget htail (by positivity) (by positivity)).trans _)
  rw [show -(2*L) = -L + -L by ring,exp_add]
  have H := mul_le_mul_of_nonneg_right hsmall.le (show 0 ≤ exp (-L)/64 by positivity)
  nlinarith only [H]

end PredictiveMemory.Cubic
