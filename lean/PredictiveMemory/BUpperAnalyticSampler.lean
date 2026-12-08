import PredictiveMemory.BUpperForwardSampler
import PredictiveMemory.BUpperTaylor

/-! Universal real sampling of the kth derivative of any bounded analytic
signal, using only nonnegative forward times and the same weights for all signals. -/
noncomputable section
open Set Metric Complex Finset
open scoped Topology
namespace PredictiveMemory.Cubic

/-- A fixed row of forward probes measures the derivative at zero. The
Taylor truncation has exactly the same endpoint derivative, so only its
values at the actual probes contribute to the error. -/
theorem forward_analytic_sampler (d k : ℕ) (hk : k ≤ d) :
    ∃ (t w : ℕ → ℝ), (∀ i, t i ∈ Icc (0:ℝ) (1/2)) ∧
      (∑ i ∈ range (d+1), |w i|) ≤ (4*(d:ℝ)^2)^k ∧
      ∀ f : ℂ → ℂ, DiffContOnCl ℂ f (ball 0 1) → (∀ z ∈ sphere (0:ℂ) 1, ‖f z‖ ≤ 20) →
        ‖iteratedDeriv k f 0 - ∑ i ∈ range (d+1), (w i:ℂ)*f (t i)‖ ≤
          (4*(d:ℝ)^2)^k * (40*(1/2:ℝ)^(d+1)) := by
  obtain ⟨t,w,ht,hw,hm⟩ := forward_monomial_sampler d k hk
  refine ⟨t,w,ht,hw,fun f hf hb => ?_⟩
  let a := fun j : ℕ => (j.factorial:ℂ)⁻¹*iteratedDeriv j f 0
  let P := fun z : ℂ => ∑ j ∈ range (d+1), a j*z^j
  let e := 40*(1/2:ℝ)^(d+1)
  have herr (i : ℕ) : ‖f (t i) - P (t i)‖ ≤ e := (unit_taylor_bound hf hb (d+1)).2 _ (by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ht i).1]; exact (ht i).2)
  have hp : (∑ i ∈ range (d+1), (w i:ℂ)*P (t i)) = iteratedDeriv k f 0 := by
    simp only [P,Finset.mul_sum]
    rw [Finset.sum_comm]
    have hj (j : ℕ) (hj : j ∈ range (d+1)) :
      (∑ i ∈ range (d+1), (w i:ℂ)*(a j*(t i:ℂ)^j)) = if j=k then iteratedDeriv k f 0 else 0 := by
      have HM : (∑ i ∈ range (d+1), (t i:ℂ)^j * (w i:ℂ)) = ((if j=k then k.factorial else 0 : ℕ):ℂ) := by
        simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast] using
          congrArg Complex.ofReal (hm j (Finset.mem_range_succ_iff.mp hj))
      calc
        _ = a j * ∑ i ∈ range (d+1), (t i:ℂ)^j*(w i:ℂ) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        _ = _ := by rw [HM]; by_cases h : j=k <;> simp [h,a, Nat.factorial_ne_zero, mul_comm, mul_left_comm]
    rw [Finset.sum_congr rfl hj]
    simp [Finset.mem_range_succ_iff.mpr hk]
  rw [← hp,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ range (d+1), ‖(w i:ℂ)*P (t i) - (w i:ℂ)*f (t i)‖ := norm_sum_le ..
    _ ≤ ∑ i ∈ range (d+1), |w i| * e := by
          apply Finset.sum_le_sum
          intro i _
          rw [← mul_sub,norm_mul,norm_sub_rev,Complex.norm_real,Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (herr i) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hw (by dsimp [e]; positivity)

end PredictiveMemory.Cubic
