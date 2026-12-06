import PredictiveMemory.LowerFamily

/-! The signed, scalar-input polynomial fields and their size on the normalized tube. -/

noncomputable section
open scoped BigOperators
open Finset
namespace PredictiveMemory.LowerFamily

abbrev Units (n k : ℕ) := Sign (Index n k)

/-- The numerator of `c_j` in units of `1/(n+1)`. -/
def rateNum {n : ℕ} (j : Fin (n+1)) : ℕ := n+1+j.val

def rate {n : ℕ} (j : Fin (n+1)) : ℝ := rateNum j / (n+1 : ℝ)

/-- A fixed exponential scale at each local dimension. -/
def amplitude (n k : ℕ) : ℝ := 1 / (8 * (2 : ℝ) ^ ((2*(n+1)+4)*k))

theorem amplitude_pos (n k : ℕ) : 0 < amplitude n k := by unfold amplitude; positivity

def mono {n k : ℕ} {R : Type*} [CommMonoid R] (a : Index n k) (z : Fin (n+1) → R) : R :=
  ∏ j, z j ^ (a.val j : ℕ)

def polynomial {n k : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (ξ : Units n k) (z : Fin (n+1) → R) : R :=
  algebraMap ℝ R (amplitude n k) * ∑ a, algebraMap ℝ R (sign (ξ a)) * mono a z

def law {n k : ℕ} (ξ : Units n k) : UnitLaw (n+1) 1 where
  drift x j := -rate j * x j
  actuator _ x j := 1/8 + if j = 0 then polynomial ξ x else 0
  readout x := x 0

private theorem cap_le_pow (k : ℕ) (hk : 0 < k) : k + k / 4 + 1 ≤ 2^(2*k) := by
  have h := Nat.lt_two_pow_self (n := 2*k)
  omega

theorem amplitude_budget (n k : ℕ) (hk : 0 < k) :
    amplitude n k * Fintype.card (Index n k) * (k + k / 4 + 1 : ℕ) * (2:ℝ)^(k+k/4) ≤ 1/8 := by
  have hc := (index_count n k hk).2
  have hl : k + k/4 ≤ 2*k := by omega
  have hp := Nat.pow_le_pow_left (cap_le_pow k hk) (n+1)
  have hd : Fintype.card (Index n k) * (k+k/4+1) * 2^(k+k/4) ≤ 2^((2*(n+1)+4)*k) := calc
    _ ≤ ((2^(2*k))^(n+1) * 2^(2*k)) * 2^(2*k) :=
      Nat.mul_le_mul (Nat.mul_le_mul (hc.trans hp) (cap_le_pow k hk)) (Nat.pow_le_pow_right (by decide) hl)
    _ = _ := by rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]; congr 1; ring
  have hd' : (Fintype.card (Index n k) : ℝ) * (k + k / 4 + 1 : ℕ) * (2:ℝ)^(k+k/4) ≤
      2^((2*(n+1)+4)*k) := by exact_mod_cast hd
  unfold amplitude
  field_simp
  nlinarith

theorem rate_bounds {n : ℕ} (j : Fin (n+1)) : 1 ≤ rate j ∧ rate j ≤ 2 := by
  have hj : (j.val : ℝ) < n+1 := by exact_mod_cast j.isLt
  have hn : 0 < (n+1:ℝ) := by positivity
  simp only [rate, rateNum, Nat.cast_add, Nat.cast_one]
  constructor
  · apply (le_div_iff₀ hn).2; linarith [Nat.cast_nonneg (α := ℝ) j.val]
  · apply (div_le_iff₀ hn).2; linarith

theorem mono_norm_le {n k : ℕ} (a : Index n k) (z : Fin (n+1) → ℂ)
    (hz : ∀ j, ‖z j‖ ≤ 2) : ‖mono a z‖ ≤ (2:ℝ)^(k+k/4) := by
  rw [mono, norm_prod]; simp only [norm_pow]
  calc
    _ ≤ ∏ j, (2:ℝ)^(a.val j : ℕ) := by
      apply Finset.prod_le_prod (fun i _ => by positivity)
      intro i _; exact pow_le_pow_left₀ (norm_nonneg _) (hz _) _
    _ = 2^(∑ j, (a.val j : ℕ)) := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) a.property.2.1

theorem polynomial_norm_le {n k : ℕ} (hk : 0 < k) (ξ : Units n k) (z : Fin (n+1) → ℂ)
    (hz : ∀ j, ‖z j‖ ≤ 2) : ‖polynomial ξ z‖ ≤ 1 / 8 := by
  change ‖(amplitude n k : ℂ) * ∑ a, (sign (ξ a) : ℂ) * mono a z‖ ≤ 1/8
  simp only [ norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (amplitude_pos n k)]
  calc
    _ ≤ amplitude n k * ∑ _ : Index n k, (2:ℝ)^(k+k/4) := by
      apply mul_le_mul_of_nonneg_left _ (amplitude_pos n k).le
      apply (norm_sum_le _ _).trans; apply Finset.sum_le_sum; intro a _
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sign, one_mul] using mono_norm_le a z hz
    _ = amplitude n k * Fintype.card (Index n k) * (2:ℝ)^(k+k/4) := by simp [mul_assoc]
    _ ≤ _ := by
      apply le_trans _ (amplitude_budget n k hk); apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_mul_of_one_le_right (mul_nonneg (amplitude_pos n k).le (Nat.cast_nonneg _)) (by exact_mod_cast (show 1 ≤ k+k/4+1 by omega))

theorem polynomial_differentiable {n k : ℕ} (ξ : Units n k) :
    Differentiable ℂ (polynomial ξ : (Fin (n+1) → ℂ) → ℂ) := by
  unfold polynomial mono
  fun_prop

theorem polynomial_complex_ofReal {n k : ℕ} (ξ : Units n k) (x : State (n+1)) :
    polynomial ξ (fun j => (x j : ℂ)) = ((polynomial ξ x : ℝ) : ℂ) := by
  simp [polynomial, mono]

private theorem tube_coord {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ tube n) (i : Fin n) : ‖z i‖ ≤ 2 := by
  obtain ⟨x, hx, hxz⟩ := hz
  have h := norm_sub_le (z i - (x i : ℂ)) (-(x i : ℂ)); simp only [sub_neg_eq_add, sub_add_cancel,
    norm_neg, Complex.norm_real, Real.norm_eq_abs] at h
  linarith [hxz i, hx i]

theorem law_holomorphic {n k : ℕ} (hk : 0 < k) (ξ : Units n k) :
    (∀ i, HasNormalizedExtension (fun x => (law ξ).drift x i)) ∧
    (∀ i, HasNormalizedExtension (fun x => (law ξ).actuator 0 x i)) ∧
    HasNormalizedExtension (law ξ).readout := by
  constructor
  · intro i; refine ⟨fun z => -(rate i : ℂ) * z i, (by fun_prop : Differentiable ℂ _).differentiableOn, ?_, ?_⟩
    · intro z hz; rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [(rate_bounds i).1])]
      exact (mul_le_mul (rate_bounds i).2 (tube_coord hz i) (norm_nonneg _) (by norm_num)).trans (by norm_num)
    · intro x _; simp [law]
  constructor
  · intro i; by_cases h : i = 0
    · subst i; refine ⟨fun z => (1:ℂ)/8 + polynomial ξ z,
        ((differentiable_const ((1:ℂ)/8)).add (polynomial_differentiable ξ)).differentiableOn, ?_, ?_⟩
      · intro z hz; apply (norm_add_le _ _).trans
        have := polynomial_norm_le hk ξ z (tube_coord hz); norm_num; linarith
      · intro x _; simp [law, polynomial_complex_ofReal]
    · refine ⟨fun _ => (1:ℂ)/8, differentiableOn_const _, ?_, ?_⟩
      · intro z _; norm_num
      · intro x _; simp [law, h]
  · refine ⟨fun z => z 0, (by fun_prop : Differentiable ℂ _).differentiableOn, ?_, ?_⟩
    · intro z hz; linarith [tube_coord hz (0 : Fin (n+1))]
    · intro _ _; rfl

end PredictiveMemory.LowerFamily
