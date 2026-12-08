import PredictiveMemory.BPhysicalCoefficientSampling
import Mathlib.Analysis.Complex.AbsMax

/-! Global coefficient and negative-displacement bounds for a polynomial
bounded on the reachable nonnegative displacement interval. -/

noncomputable section
open Real Complex Finset Polynomial Set Metric
namespace PredictiveMemory.BPhysical.PhaseGrowth

private def liftPoly (P : ℂ[X]) (d : ℕ) (S : ℝ) (z : ℂ) :=
  ∑ k ∈ range (d+1), P.coeff k * (-(S:ℂ)/4)^k * (z-1)^(2*k) * z^(d-k)

private theorem lift_eq (P : ℂ[X]) {d : ℕ} (hd : P.natDegree ≤ d) (S : ℝ) {z : ℂ} (hz : z ≠ 0) :
    liftPoly P d S z = z^d * P.eval (-(S:ℂ)*(z-1)^2/(4*z)) := by
  rw [eval_eq_sum_range' (by omega : P.natDegree < d+1),mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [div_pow,div_pow,mul_pow,mul_pow,pow_mul]
  apply (mul_left_inj' (pow_ne_zero k hz)).mp
  field_simp
  rw [mul_assoc _ (z^(d-k)),← pow_add,Nat.sub_add_cancel hk']

private theorem boundary_argument {z : ℂ} (hz : ‖z‖ = 1) (S : ℝ) :
    -(S:ℂ)*(z-1)^2/(4*z) = ((S*‖z-1‖^2/4:ℝ):ℂ) := by
  have hne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hzconj : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]; norm_num
  rw [Complex.norm_sub_one_sq_eq_of_norm_eq_one hz]
  push_cast
  have hre : 2*(z.re:ℂ) = z + star z := by
    simpa only [Complex.star_def,Complex.ofReal_mul,Complex.ofReal_ofNat] using (Complex.add_conj z).symm
  apply (div_eq_div_iff (by exact mul_ne_zero (by norm_num) hne) (by norm_num)).mpr
  linear_combination (S:ℂ)*z*4*hre + (4:ℂ)*(S:ℂ)*hzconj

/-- Bernstein's extrapolation bound on the negative real ray. The constant
in the exponential is independent of the approximation parameters. -/
theorem negative {S H : ℝ} (hS : 0 < S) (hH : 0 ≤ H) (P : ℂ[X]) {d : ℕ}
    (hd : P.natDegree ≤ d) (hb : ∀ x ∈ Icc (0:ℝ) S, ‖P.eval (x:ℂ)‖ ≤ H) {b : ℝ} (h0 : 0 ≤ b) :
    ‖P.eval (-(b:ℂ))‖ ≤ H*Real.exp (4*d*Real.sqrt (b/S)) := by
  have hbound {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖liftPoly P d S z‖ ≤ H := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball (x:=0) (r:=1))
      (f:=liftPoly P d S) (by apply Differentiable.diffContOnCl; unfold liftPoly; fun_prop) _ _
    · intro w hw
      have hn : ‖w‖ = 1 := by simpa [frontier_ball (0:ℂ) (by norm_num : (0:ℝ)≠1).symm] using hw
      have h2 : ‖w-1‖ ≤ 2 := (norm_sub_le ..).trans (by simp [hn]; norm_num)
      have hsq : ‖w-1‖^2 ≤ 4 := by nlinarith [mul_self_le_mul_self (norm_nonneg _) h2]
      rw [lift_eq P hd S (norm_ne_zero_iff.mp (by rw [hn]; norm_num)),boundary_argument hn,
        norm_mul,norm_pow,hn,one_pow,one_mul]
      exact hb _ ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_left hsq hS.le]⟩
    · simpa [closure_ball (0:ℂ) (by norm_num : (0:ℝ) ≠ 1).symm] using hz
  let u := b/S
  let A := Real.sqrt (1+u)
  let B := Real.sqrt u
  let v := A+B
  have hu : 0 ≤ u := div_nonneg h0 hS.le
  have hA : A^2 = 1+u := Real.sq_sqrt (by linarith)
  have hB : B^2 = u := Real.sq_sqrt hu
  have hA1 : 1 ≤ A := by dsimp [A]; exact (Real.one_le_sqrt).mpr (by linarith)
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hv : 1 ≤ v := by dsimp [v]; linarith
  have hvp : 0 < v := zero_lt_one.trans_le hv
  have hinv : v⁻¹ = A-B := by
    apply (mul_left_inj' hvp.ne').mp
    rw [inv_mul_cancel₀ hvp.ne']
    dsimp [v]; nlinarith
  let q := v⁻¹^2
  have hq : 0 < q := sq_pos_of_pos (inv_pos.mpr hvp)
  have hq1 : q ≤ 1 := by dsimp [q]; exact pow_le_one₀ (inv_pos.mpr hvp).le (inv_le_one_of_one_le₀ hv)
  have hV : v ≤ 1+2*B := by
    have hab : A ≤ 1+B := by nlinarith [sq_nonneg (A-(1+B)),mul_self_le_mul_self hB0 (by linarith : B≤B+1)]
    dsimp [v]; linarith
  have he : v ≤ Real.exp (2*B) := hV.trans (by linarith [Real.add_one_le_exp (2*B)])
  have harg : -S*(q-1)^2/(4*q) = -b := by
    have hv1 : v*v⁻¹ = 1 := mul_inv_cancel₀ hvp.ne'
    have hh : (q-1) = v⁻¹*(v⁻¹-v) := by dsimp [q]; nlinarith
    apply (div_eq_iff (by positivity : 4*q ≠ 0)).mpr
    rw [hh, mul_pow,show v⁻¹-v = -2*B by rw [hinv]; dsimp [v]; ring]
    dsimp only [q]
    rw [mul_pow,hB]
    dsimp [u]
    field_simp
    ring
  have ht := hbound (z:=(q:ℂ)) (by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq] using hq1)
  rw [lift_eq P hd S (by exact_mod_cast hq.ne'),show -(S:ℂ)*((q:ℂ)-1)^2/(4*(q:ℂ)) = -(b:ℂ) by exact_mod_cast harg,
    norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq] at ht
  calc
    _ ≤ H / q^d := (le_div_iff₀ (pow_pos hq d)).mpr (by linarith)
    _ = H*(v^2)^d := by simp [q,div_eq_mul_inv]
    _ ≤ H*((Real.exp (2*B))^2)^d := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_nat_mul]; congr 2; dsimp [B,u]; ring

/-- Any bounded phase polynomial, expanded in physical displacement
coordinates, has exponential total monomial coefficient cost. -/
theorem coefficient_sum {S H : ℝ} (hS : 0 < S) (hH : 0 ≤ H) (P : ℂ[X]) {d : ℕ}
    (hd : 1 ≤ d) (hPd : P.natDegree ≤ d) (hb : ∀ x ∈ Icc (0:ℝ) S, ‖P.eval (x:ℂ)‖ ≤ H) :
    ∑ k ∈ range (d+1), ‖P.coeff k‖ ≤ H*(32*Real.exp 1/(min S 1))^d := by
  let h := min S 1
  have hh : 0 < h := lt_min hS zero_lt_one
  have hh' : h ≤ 1 := min_le_right .. 
  have hhS : h ≤ S := min_le_left ..
  have hu := (one_le_inv₀ hh).mpr hh'
  have hdp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hnode (i : ℕ) (hi : i ∈ range (d+1)) : h*CoefficientSampling.node d i ∈ Icc (0:ℝ) S := by
    unfold CoefficientSampling.node
    refine ⟨by positivity,(mul_le_of_le_one_right hh.le ((div_le_one hdp).mpr ?_)).trans hhS⟩
    exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hk (j : ℕ) (hj : j ∈ range (d+1)) : ‖P.coeff j‖ ≤ H*(16*Real.exp 1)^d*h⁻¹^d := by
    let a := fun n : ℕ => if n=j then (1:ℝ) else 0
    have ha (n : ℕ) (_ : n ≤ d) : |a n| ≤ 1 := by dsimp [a]; split <;> norm_num
    have he := CoefficientSampling.functional_error hd le_rfl hh hh' (le_refl (0:ℝ)) a ha
      P.eval P.coeff (by intro i _; rw [← Complex.ofReal_mul,← eval_eq_sum_range' (by omega : P.natDegree < d+1)]; simp)
    simp only [mul_zero,norm_le_zero_iff,sub_eq_zero] at he
    have hs : (∑ k ∈ range (d+1), (a k:ℂ)*P.coeff k) = P.coeff j := by
      rw [Finset.sum_eq_single_of_mem j hj]
      · simp [a]
      · intro k _ hkj; simp [a,hkj]
    rw [hs] at he
    rw [← he]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ i ∈ range (d+1), |CoefficientSampling.weight d d h a i| * H := by
        apply sum_le_sum; intro i hi
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,← Complex.ofReal_mul]
        exact mul_le_mul_of_nonneg_left (hb _ (hnode i hi)) (abs_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul]
        exact (mul_le_mul_of_nonneg_right (CoefficientSampling.mass_bound hd le_rfl hh hh' a ha) hH).trans_eq (by ring)
  calc
    _ ≤ ∑ _k ∈ range (d+1), H*(16*Real.exp 1)^d*h⁻¹^d := sum_le_sum hk
    _ = ((d:ℝ)+1) * (H*(16*Real.exp 1)^d*h⁻¹^d) := by simp
    _ ≤ (2:ℝ)^d * (H*(16*Real.exp 1)^d*h⁻¹^d) := by
      gcongr
      exact_mod_cast Nat.lt_two_pow_self (n:=d)
    _ = _ := by change _ = H*(32*Real.exp 1/h)^d
                rw [show (32:ℝ)*Real.exp 1/h = 2*(16*Real.exp 1)*h⁻¹ by ring,
                  mul_pow (2*(16*Real.exp 1)) h⁻¹,mul_pow (2:ℝ) (16*Real.exp 1)]; ring

end PredictiveMemory.BPhysical.PhaseGrowth
