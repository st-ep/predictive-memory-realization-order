import PredictiveMemory.LowerPulseInterpolation

/-! Uniform Taylor truncation on the half unit disk. -/
noncomputable section
open Set Filter Metric Complex Finset
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

theorem unit_taylor_bound {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (ball 0 1))
    (hb : ∀ z ∈ sphere (0:ℂ) 1, ‖f z‖ ≤ 20) (d : ℕ) :
    let a := fun k : ℕ => (k.factorial:ℂ)⁻¹ * iteratedDeriv k f 0
    (∀ k, ‖a k‖ ≤ 20) ∧ ∀ z : ℂ, ‖z‖ ≤ 1/2 →
      ‖f z - ∑ i ∈ range d, a i*z^i‖ ≤ 40*(1/2:ℝ)^d := by
  let a (k : ℕ) := (k.factorial:ℂ)⁻¹ * iteratedDeriv k f 0
  have ha (k : ℕ) : ‖a k‖ ≤ 20 := by
    have hh := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by norm_num) hf hb
    have hfac : 0 < (k.factorial:ℝ) := by positivity
    simp only [a,norm_mul,norm_inv,Complex.norm_natCast]
    apply (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hfac.le)).trans_eq
    field_simp; simp
  refine ⟨ha,fun z hz => ?_⟩
  change ‖f z - ∑ i ∈ range d, a i*z^i‖ ≤ _
  have hsum : HasSum (fun k => a k*z^k) (f z) := by
    simpa [a,smul_eq_mul,mul_left_comm,mul_comm,mul_assoc] using Complex.hasSum_taylorSeries_on_ball
      hf.differentiableOn (mem_ball_zero_iff.mpr (hz.trans_lt (by norm_num : (1:ℝ)/2 < 1)))
  have hmajor (k : ℕ) : ‖a (k+d)*z^(k+d)‖ ≤ (20*(1/2:ℝ)^d)*(1/2:ℝ)^k := by
    rw [norm_mul,norm_pow]
    apply (mul_le_mul (ha _) (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (by norm_num)).trans_eq
    rw [pow_add]; ring
  have hseries : Summable (fun k : ℕ => (20*(1/2:ℝ)^d)*(1/2:ℝ)^k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have habs := Summable.of_nonneg_of_le (fun k => norm_nonneg (a (k+d)*z^(k+d))) hmajor hseries
  have he := hsum.summable.sum_add_tsum_nat_add d
  rw [hsum.tsum_eq] at he
  rw [show f z - ∑ i ∈ range d, a i*z^i = ∑' k, a (k+d)*z^(k+d) by rw [←he]; abel]
  apply ((norm_tsum_le_tsum_norm habs).trans (habs.tsum_mono hseries hmajor)).trans_eq
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

end PredictiveMemory.Cubic
