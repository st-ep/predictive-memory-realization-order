import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic

/-! Positive-time extrapolation of a bounded holomorphic lifted pulse observable.
We use nodes s,2s,…,ns. Binomial weights give an explicit coefficient budget. -/

noncomputable section
open Set Metric Finset Complex
namespace PredictiveMemory.LowerPulse

def diffWeight (n k : ℕ) : ℝ := (-1:ℝ)^(n-k) * n.choose k

theorem diffWeight_budget (n : ℕ) : ∑ k ∈ range (n+1), |diffWeight n k| = 2^n := by
  simp only [diffWeight,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast]
  exact_mod_cast Nat.sum_range_choose n

private theorem cancel_samples (n : ℕ) (a : ℕ → ℂ) (s : ℂ) :
    ∑ k ∈ range (n+1), (diffWeight n k : ℂ) *
      (∑ i ∈ range n, a i * ((k:ℂ)*s)^i) = 0 := by
  let f := fun r : ℂ => ∑ i ∈ range n, (a i * s^i) * r^i
  have h := congrFun (fwdDiff_iter_sum_mul_pow_eq_zero (n:=n) (fun i => a i * s^i)) (0:ℂ)
  rw [fwdDiff_iter_eq_sum_shift] at h
  change _ = (0:ℂ) at h
  rw [← h]
  apply sum_congr rfl; intro k _
  simp only [nsmul_eq_mul,zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Int.cast_natCast,mul_one,zero_add,diffWeight,ofReal_mul,ofReal_pow,ofReal_neg,ofReal_one,ofReal_natCast]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- Cauchy's estimate and Taylor convergence give a geometric, explicit remainder
on the smaller disk. The polynomial is common to every positive real sample. -/
theorem holomorphic_tail {f : ℂ → ℂ} {r C h : ℝ} (hr : 0 < r) (hh : 0 ≤ h) (hhr : h < r)
    (hC : 0 ≤ C) (hf : DiffContOnCl ℂ f (ball 0 r))
    (hb : ∀ z ∈ sphere (0:ℂ) r, ‖f z‖ ≤ C) (n : ℕ) :
    ∃ a : ℕ → ℂ, ∀ z : ℂ, ‖z‖ ≤ h →
      ‖f z - ∑ i ∈ range n, a i*z^i‖ ≤ C*(h/r)^n/(1-h/r) := by
  let a := fun i : ℕ => ((i.factorial : ℂ)⁻¹) * iteratedDeriv i f 0
  refine ⟨a,fun z hz => ?_⟩
  have hsum : HasSum (fun i => a i*z^i) (f z) := by
    have hh' := Complex.hasSum_taylorSeries_on_ball hf.differentiableOn
      (mem_ball_zero_iff.mpr (hz.trans_lt hhr))
    simpa [a,smul_eq_mul,mul_left_comm,mul_comm,mul_assoc] using hh'
  have ha (i : ℕ) : ‖a i‖ ≤ C/r^i := by
    have hder := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i hr hf hb
    have hfac : 0 < (i.factorial:ℝ) := by positivity
    simp only [a,norm_mul,norm_inv,Complex.norm_natCast]
    calc
      _ ≤ (i.factorial:ℝ)⁻¹ * ((i.factorial:ℝ)*C/r^i) := mul_le_mul_of_nonneg_left hder (by positivity)
      _ = _ := by field_simp
  let u := h/r
  have hu : 0 ≤ u := div_nonneg hh hr.le
  have hu1 : u < 1 := (div_lt_one hr).mpr hhr
  have ht (i : ℕ) : ‖a i*z^i‖ ≤ C*u^i := by
    rw [norm_mul,norm_pow]
    calc
      _ ≤ (C/r^i)*h^i := mul_le_mul (ha i) (pow_le_pow_left₀ (norm_nonneg _) hz i) (by positivity) (by positivity)
      _ = _ := by simp only [u,div_pow]; ring
  have hs : Summable (fun i : ℕ => C*u^n*u^i) := (summable_geometric_of_lt_one hu hu1).mul_left _
  have hsum' := hsum.summable.sum_add_tsum_nat_add n
  rw [hsum.tsum_eq] at hsum'
  have he : f z - ∑ i ∈ range n, a i*z^i = ∑' i, a (i+n)*z^(i+n) := by
    rw [← hsum']; abel
  rw [he]
  have major (i : ℕ) : ‖a (i+n)*z^(i+n)‖ ≤ C*u^n*u^i := by
    convert ht (i+n) using 1; rw [pow_add]; ring
  have hsn := Summable.of_nonneg_of_le (fun i : ℕ => norm_nonneg (a (i+n)*z^(i+n))) major hs
  calc
    _ ≤ ∑' i : ℕ, C*u^n*u^i := (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_mono hs major)
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hu hu1]; rfl

/-- Extrapolation at zero by the nonzero time nodes of a forward difference.
The zero-node coefficient has modulus one. -/
theorem positive_time_interpolation {f : ℂ → ℂ} {r C s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hC : 0 ≤ C) (hf : DiffContOnCl ℂ f (ball 0 r))
    (hb : ∀ z ∈ sphere (0:ℂ) r, ‖f z‖ ≤ C) (n : ℕ) (hn : n*s < r) :
    ‖(diffWeight n 0 : ℂ) * f 0 +
      ∑ k ∈ range n, (diffWeight n (k+1):ℂ) * f (((k+1:ℕ):ℂ)*s)‖ ≤
      2^n * (C*(n*s/r)^n/(1-n*s/r)) := by
  obtain ⟨a,ha⟩ := holomorphic_tail hr (by positivity : 0 ≤ (n:ℝ)*s) hn hC hf hb n
  let P := fun z : ℂ => ∑ i ∈ range n, a i*z^i
  have he : (diffWeight n 0 : ℂ)*f 0 + ∑ k ∈ range n,
      (diffWeight n (k+1):ℂ)*f (((k+1:ℕ):ℂ)*s) = ∑ k ∈ range (n+1),
      (diffWeight n k:ℂ) * (f ((k:ℂ)*s) - P ((k:ℂ)*s)) := by
    simp only [mul_sub,sum_sub_distrib,P,cancel_samples,sub_zero]
    rw [sum_range_succ']; simp [add_comm]
  rw [he]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ k ∈ range (n+1), |diffWeight n k| * (C*(n*s/r)^n/(1-n*s/r)) := by
      apply sum_le_sum; intro k hk
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left (ha _ ?_) (abs_nonneg _)
      rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk)) hs.le
    _ = _ := by rw [← sum_mul,diffWeight_budget]

def extrapWeight (n k : ℕ) : ℝ := -diffWeight n 0 * diffWeight n (k+1)

theorem abs_diffWeight_zero (n : ℕ) : |diffWeight n 0| = 1 := by simp [diffWeight,abs_pow]

theorem extrapWeight_budget (n : ℕ) : ∑ k ∈ range n, |extrapWeight n k| ≤ 2^n := by
  have hh := diffWeight_budget n
  rw [sum_range_succ',abs_diffWeight_zero] at hh
  simp only [extrapWeight,abs_mul,abs_neg,abs_diffWeight_zero,one_mul]
  linarith

/-- The actual linear combination of forward endpoint values used to recover
a word of length q. A missing pulse is represented by a zero-duration interval. -/
def pulseWeight (n q : ℕ) (s : ℝ) (k : ℕ) (I : Finset (Fin q)) : ℝ :=
  extrapWeight n k / (((k+1:ℕ):ℝ)*s)^q * (-1:ℝ)^(q-I.card)

theorem pulseWeight_budget (n q : ℕ) {s : ℝ} (hs : 0 < s) :
    ∑ k ∈ range n, ∑ I : Finset (Fin q), |pulseWeight n q s k I| ≤ 2^n*((2/s)^q) := by
  have h (k : ℕ) : ∑ I : Finset (Fin q), |pulseWeight n q s k I| ≤ |extrapWeight n k| *((2/s)^q) := by
    have hs1 : s ≤ ((k+1:ℕ):ℝ)*s := by push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    calc
      _ = (2:ℝ)^q * (|extrapWeight n k| / (((k+1:ℕ):ℝ)*s)^q) := by
        simp [pulseWeight,abs_mul,abs_pow,abs_div,Fintype.card_finset,abs_of_pos hs,
          abs_of_nonneg (show 0 ≤ (k:ℝ)+1 by positivity)]
      _ ≤ (2:ℝ)^q * (|extrapWeight n k|/s^q) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hs q) (pow_le_pow_left₀ hs.le hs1 q)) (by positivity)
      _ = _ := by rw [div_pow]; ring
  calc
    _ ≤ ∑ k ∈ range n, |extrapWeight n k| * (2/s)^q := sum_le_sum fun k _ => h k
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (extrapWeight_budget n) (by positivity)

/-- Positive-time recovery of the mixed coefficient from all subset experiments.
The common data table F I z is the endpoint of the word with precisely the pulses
in I retained, each of duration z. The hypothesis on g includes the removable
singularity at zero; this lemma needs holomorphy only for the resulting one-variable function. -/
theorem positive_pulse_recovery (q n : ℕ) (F : Finset (Fin q) → ℂ → ℂ) (g : ℂ → ℂ)
    {r s M : ℝ} (hr : 0 < r) (hs : 0 < s) (hM : 0 ≤ M) (hn : n*s < r)
    (hf : DiffContOnCl ℂ g (ball 0 r))
    (hquot : ∀ z ≠ (0:ℂ), g z = (z^q)⁻¹ * ∑ I, ((-1:ℂ)^(q-I.card)) * F I z)
    (hb : ∀ I z, z ∈ sphere (0:ℂ) r → ‖F I z‖ ≤ M) :
    ‖g 0 - ∑ k ∈ range n, ∑ I : Finset (Fin q),
      (pulseWeight n q s k I : ℂ) * F I (((k+1:ℕ):ℂ)*s)‖ ≤
      2^n * (((2/r)^q*M)*(n*s/r)^n/(1-n*s/r)) := by
  have hbound (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) : ‖g z‖ ≤ (2/r)^q*M := by
    have hzr : ‖z‖ = r := by simpa [mem_sphere] using hz
    have hzne : z ≠ 0 := fun h => by simp [h] at hzr; linarith
    rw [hquot z hzne,norm_mul,norm_inv,norm_pow,hzr]
    have hsum : ‖∑ I : Finset (Fin q), (-1:ℂ)^(q-I.card) * F I z‖ ≤ (2:ℝ)^q*M := by
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _I : Finset (Fin q), M := sum_le_sum fun I _ => by simpa [norm_mul,norm_pow] using hb I z hz
        _ = _ := by simp [Fintype.card_finset]
    calc
      _ ≤ (r^q)⁻¹*((2:ℝ)^q*M) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by rw [div_pow]; ring
  have h := positive_time_interpolation hr hs (by positivity) hf hbound n hn
  let w : ℂ := diffWeight n 0
  have hw : ‖w‖ = 1 := by simpa [w,Real.norm_eq_abs] using abs_diffWeight_zero n
  have hwsq : w*w = 1 := by
    dsimp [w,diffWeight]; push_cast; simp [← mul_pow]
  have he : w * (w * g 0 + ∑ k ∈ range n, (diffWeight n (k+1):ℂ) * g (((k+1:ℕ):ℂ)*s)) =
      g 0 - ∑ k ∈ range n, ∑ I : Finset (Fin q), (pulseWeight n q s k I:ℂ)*F I (((k+1:ℕ):ℂ)*s) := by
    rw [mul_add,← mul_assoc,hwsq,one_mul,sub_eq_add_neg,mul_sum,←sum_neg_distrib]
    congr 1
    apply sum_congr rfl; intro k _
    have hzne : (((k+1:ℕ):ℂ)*(s:ℂ)) ≠ 0 := by exact_mod_cast (show ((k+1:ℕ):ℝ)*s ≠ 0 by positivity)
    rw [hquot _ hzne,←mul_assoc,←mul_assoc,mul_sum,←sum_neg_distrib]
    apply sum_congr rfl; intro I _
    simp only [w,pulseWeight,extrapWeight,ofReal_mul,ofReal_div,ofReal_pow,ofReal_neg,ofReal_one,ofReal_natCast]
    ring
  rw [← he,norm_mul,hw,one_mul]
  exact h

end PredictiveMemory.LowerPulse
