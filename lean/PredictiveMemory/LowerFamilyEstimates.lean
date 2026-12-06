import PredictiveMemory.LowerFamilyFields

/-! Real cube face and Euclidean dissipation estimates for the polynomial law. -/

noncomputable section
open scoped BigOperators
open Finset
namespace PredictiveMemory.LowerFamily

private theorem prod_sub_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i-g i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have e : f i * (∏ j ∈ s, f j) - g i * (∏ j ∈ s, g j) =
        (f i - g i) * (∏ j ∈ s, f j) + g i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) := by ring
    rw [e]; apply (abs_add_le _ _).trans; rw [abs_mul, abs_mul]
    apply add_le_add
    · rw [Finset.abs_prod]; apply mul_le_of_le_one_right (abs_nonneg _)
      exact Finset.prod_le_one (fun j _ => abs_nonneg _) (fun j _ => hf j)
    · exact (mul_le_of_le_one_left (abs_nonneg _) (hg _)).trans ih

theorem mono_diff {n k : ℕ} (a : Index n k) {x y : State (n+1)} (hx : x ∈ cube _) (hy : y ∈ cube _) :
    |mono a x - mono a y| ≤ (∑ j, (a.val j : ℕ)) * ‖x-y‖ := by
  have power (z : State (n+1)) (hz : z ∈ cube _) (i : Fin (n+1)) : |z i ^ (a.val i : ℕ)| ≤ 1 :=
    by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hz i)
  apply (prod_sub_le Finset.univ _ _ (power x hx) (power y hy)).trans
  rw [Nat.cast_sum, Finset.sum_mul]; apply Finset.sum_le_sum; intro i _
  apply (abs_pow_sub_pow_le (a := x i) (b := y i) (n := (a.val i : ℕ))).trans
  calc
    _ ≤ |x i-y i| * (a.val i : ℕ) := mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (le_max_of_le_left (abs_nonneg _)) (max_le (hx i) (hy i)))
    _ ≤ _ := by rw [mul_comm]; gcongr; exact norm_le_pi_norm (x-y) i

theorem polynomial_lipschitz {n k : ℕ} (hk : 0 < k) (ξ : Units n k)
    {x y : State (n+1)} (hx : x ∈ cube _) (hy : y ∈ cube _) :
    |polynomial ξ x - polynomial ξ y| ≤ (1/8) * ‖x-y‖ := by
  have hd : (amplitude n k * Fintype.card (Index n k)) * (k+k/4 : ℕ) ≤ 1/8 := by
    apply le_trans _ (amplitude_budget n k hk)
    have ha := amplitude_pos n k
    calc
      _ ≤ amplitude n k * Fintype.card (Index n k) * (k+k/4+1 : ℕ) := mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.le_succ (k+k/4))) (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  simp only [polynomial, Algebra.algebraMap_self_apply, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (amplitude_pos n k)]
  calc
    _ ≤ amplitude n k * ∑ _ : Index n k, ((k+k/4 : ℕ) : ℝ) * ‖x-y‖ := by
      apply mul_le_mul_of_nonneg_left _ (amplitude_pos n k).le
      apply (Finset.abs_sum_le_sum_abs ..).trans; apply Finset.sum_le_sum; intro a _
      rw [abs_mul, abs_sign, one_mul]
      apply (mono_diff a hx hy).trans; apply mul_le_mul_of_nonneg_right _ (norm_nonneg _); exact_mod_cast a.property.2.1
    _ = (amplitude n k * Fintype.card (Index n k) * (k+k/4 : ℕ)) * ‖x-y‖ := by simp [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hd (norm_nonneg _)

theorem polynomial_bound {n k : ℕ} (hk : 0 < k) (ξ : Units n k) {x : State (n+1)} (hx : x ∈ cube _) :
    |polynomial ξ x| ≤ 1/8 := by
  have h := polynomial_norm_le hk ξ (fun i => (x i : ℂ)) (fun j => by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using (hx j).trans (by norm_num : (1:ℝ) ≤ 2))
  simpa [polynomial_complex_ofReal] using h

theorem law_field {n k : ℕ} (ξ : Units n k) (x : State (n+1)) (u : Control 1) (j : Fin (n+1)) :
    (law ξ).field x u j = -rate j * x j + u.val 0 * (1/8 + if j=0 then polynomial ξ x else 0) := by
  simp [UnitLaw.field, law]

/-- The field points strictly inward on both real faces in every coordinate. -/
theorem law_faces {n k : ℕ} (hk : 0 < k) (ξ : Units n k) {x : State (n+1)} (hx : x ∈ cube _) (u : Control 1)
    (j : Fin (n+1)) : (x j=1 → (law ξ).field x u j ≤ -3/4) ∧ (x j = -1 → 3/4 ≤ (law ξ).field x u j) := by
  rw [law_field]
  have h : |u.val 0 * (1/8 + if j=0 then polynomial ξ x else 0)| ≤ 1/4 := by
    rw [abs_mul]; apply (mul_le_mul (u.property 0) (abs_add_le _ _) (abs_nonneg _) (by norm_num)).trans
    rw [one_mul, abs_of_pos (by norm_num : 0 < (1:ℝ)/8)]; split_ifs
    · linarith [polynomial_bound hk ξ hx]
    · norm_num
  obtain ⟨l,r⟩ := abs_le.mp h
  constructor <;> intro hj <;> rw [hj] <;> linarith [(rate_bounds j).1]

private theorem norm_sq_le_energy {n : ℕ} (x y : State n) : ‖x-y‖^2 ≤ ∑ i, (x i-y i)^2 := by
  have hE : 0 ≤ ∑ i, (x i-y i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hN : ‖x-y‖ ≤ Real.sqrt (∑ i, (x i-y i)^2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr; intro i
    rw [Real.norm_eq_abs]; apply (Real.le_sqrt (abs_nonneg _) hE).mpr
    rw [sq_abs]; exact Finset.single_le_sum (fun j _ => sq_nonneg (x j-y j)) (Finset.mem_univ i)
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hN |>.trans (Real.sq_sqrt hE).le

/-- Strong one-sided Euclidean bound for the controlled field on the cube. -/
theorem law_dissipative {n k : ℕ} (hk : 0 < k) (ξ : Units n k) {x y : State (n+1)}
    (hx : x ∈ cube _) (hy : y ∈ cube _) (u : Control 1) :
    (∑ j, (x j-y j) * ((law ξ).field x u j - (law ξ).field y u j)) ≤
      -(7/8) * ∑ j, (x j-y j)^2 := by
  have hcross : (x 0-y 0) * (u.val 0 * (polynomial ξ x - polynomial ξ y)) ≤ (1/8) * ∑ j, (x j-y j)^2 := by
    apply (le_abs_self _).trans; rw [abs_mul, abs_mul]
    calc
      _ ≤ ‖x-y‖ * (1 * ((1/8)*‖x-y‖)) := by
        apply mul_le_mul (norm_le_pi_norm (x-y) 0) _ (by positivity) (norm_nonneg _)
        exact mul_le_mul (u.property 0) (polynomial_lipschitz hk ξ hx hy) (abs_nonneg _) (by norm_num)
      _ = (1/8) * ‖x-y‖^2 := by ring
      _ ≤ _ := by gcongr; exact norm_sq_le_energy x y
  have hd : (∑ j, -rate j * (x j-y j)^2) ≤ -(∑ j, (x j-y j)^2) := by
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_le_sum; intro j _
    nlinarith [mul_nonneg (sub_nonneg.mpr (rate_bounds j).1) (sq_nonneg (x j-y j))]
  have he (j : Fin (n+1)) : (x j-y j) * ((law ξ).field x u j - (law ξ).field y u j) =
      -rate j * (x j-y j)^2 + if j=0 then (x 0-y 0) * (u.val 0 * (polynomial ξ x - polynomial ξ y)) else 0 := by
    rw [law_field, law_field]; split_ifs with h <;> first | subst j; ring | ring
  simp_rw [he]; rw [Finset.sum_add_distrib]; simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  linarith

end PredictiveMemory.LowerFamily
