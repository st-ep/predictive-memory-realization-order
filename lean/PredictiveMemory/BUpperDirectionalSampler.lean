import PredictiveMemory.BUpperSinglePulse

/-! One derivative of any charted test is approximated by the same signed
row of genuine constant-input pulses. -/
noncomputable section
open Set Filter Metric Finset
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

theorem directional_sampler {r c : ℝ} (hr : 0 < r) (hr' : r ≤ 1/16) (hc : 0 < c) (hsize : c*480 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∃ (N : ℕ) (duration weight : ℕ → ℝ),
      (∀ i, duration i ∈ Icc (0:ℝ) (c/2)) ∧ (∑ i ∈ range N, |weight i|) ≤ C*L^2 ∧
      ∀ {n : ℕ} (U : NormalizedUnit n 1) (x : Control n) (v : Control 1) (g : Upper.CState n → ℂ)
        (B : ℝ), 0 < B → DifferentiableOn ℂ g (ball (Upper.complexify x.val) (2*r)) →
        (∀ z ∈ ball (Upper.complexify x.val) (2*r), ‖g z‖ ≤ B) →
        ‖fderiv ℂ g (Upper.complexify x.val) (Upper.complexify (U.field x.val v)) -
          ∑ i ∈ range N, (weight i:ℂ) * g (Upper.complexify (constantPulse U x v (duration i)))‖ ≤
          (B/c)*(Real.exp (-L)/64) := by
  obtain ⟨C,hC,H⟩ := forward_sampling_budget 1
  refine ⟨C/c,div_pos hC hc,?_⟩
  filter_upwards [H] with L hL
  obtain ⟨N,t,w,ht,hw,hf⟩ := hL
  refine ⟨N,(c*t ·),(w · / c),fun i => ⟨mul_nonneg hc.le (ht i).1,by linarith only [mul_le_mul_of_nonneg_left (ht i).2 hc.le]⟩,?_,?_⟩
  · simp only [abs_div,abs_of_pos hc,←sum_div]
    have h := div_le_div_of_nonneg_right hw hc.le
    simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using h
  · intro n U x v g B hB hg hb
    obtain ⟨f,hu,hbound,hreal,hder⟩ := pulse_derivative_chart U x v hr hr' hc hsize hg hb
    let F := fun p => (B:ℂ)⁻¹ * f p
    have hcont : DiffContOnCl ℂ F (ball 0 1) := ⟨hu.differentiableOn.const_mul _,continuousOn_const.mul hu.continuousOn⟩
    have hsm (p : ℂ) (hp : p ∈ sphere (0:ℂ) 1) : ‖F p‖ ≤ 20 := by
      rw [show F p = (B:ℂ)⁻¹*f p from rfl,norm_mul,norm_inv,Complex.norm_of_nonneg hB.le]
      exact (mul_le_mul_of_nonneg_left (hbound p hp) (inv_nonneg.mpr hB.le)).trans (by rw [inv_mul_cancel₀ hB.ne']; norm_num)
    have h := hf F hcont hsm
    rw [iteratedDeriv_one,show deriv F 0 = (B:ℂ)⁻¹*deriv f 0 from deriv_const_mul_field _,hder] at h
    let a := fderiv ℂ g (Upper.complexify x.val) (Upper.complexify (U.field x.val v))
    let b := fun i => g (Upper.complexify (constantPulse U x v (c*t i)))
    have he (i : ℕ) : F (t i) = (B:ℂ)⁻¹*b i := by
      change (B:ℂ)⁻¹*f (t i) = _
      rw [hreal _ ⟨(ht i).1,(ht i).2.trans (by norm_num)⟩]
    simp only [he] at h
    have hbc : (B:ℂ) ≠ 0 := by exact_mod_cast hB.ne'
    have hcc : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have eqn : a-(∑ i ∈ range N, ((w i/c:ℝ):ℂ)*b i) =
        ((B/c:ℝ):ℂ)*((B:ℂ)⁻¹*((c:ℂ)*a)-∑ i ∈ range N, (w i:ℂ)*((B:ℂ)⁻¹*b i)) := by
      rw [mul_sub,Finset.mul_sum]
      congr 1
      · push_cast; field_simp
      · apply Finset.sum_congr rfl
        intro i _
        push_cast
        field_simp
    change ‖a - ∑ i ∈ range N, ((w i/c:ℝ):ℂ)*b i‖ ≤ _
    rw [eqn,norm_mul,Complex.norm_of_nonneg (div_pos hB hc).le]
    exact mul_le_mul_of_nonneg_left h (div_pos hB hc).le

end PredictiveMemory.Cubic
