import PredictiveMemory.Statements
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! Jet monomials in the finite block expansion in Section 4. Jets carry a
field label, a component index, and their full derivative multiindex. -/

noncomputable section
open Real Finset Filter
open scoped BigOperators Topology

namespace PredictiveMemory.Upper

/-- For total weight ≤D it suffices to allow each derivative multiplicity up
to D. Extra inadmissible multiindices in this box cannot occur in a monomial. -/
abbrev Jet (n m D : ℕ) := Fin n × Fin (m+1) × (Fin n → Fin (D+1))

def jetWeight {n m D : ℕ} (j : Jet n m D) : ℕ :=
  1 + ∑ b, (j.2.2 b : ℕ)

def monomialWeight {n m D : ℕ} (ν : Jet n m D → Fin (D+1)) : ℕ :=
  ∑ j, jetWeight j * (ν j : ℕ)

def monomials (n m D : ℕ) : Finset (Jet n m D → Fin (D+1)) :=
  univ.filter (fun ν => monomialWeight ν ≤ D)

theorem monomials_nonempty (n m D : ℕ) : (monomials n m D).Nonempty := by
  refine ⟨0, ?_⟩
  simp [monomials, monomialWeight]

private theorem geom_cap (D : ℕ) {z : ℝ} (hz : 0 ≤ z) (h1 : z < 1) :
    ∑ k : Fin (D+1), z^(k:ℕ) ≤ (1-z)⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range]
  simpa [tsum_geometric_of_lt_one hz h1] using
    (hasSum_geometric_of_lt_one hz h1).summable.sum_le_tsum (range (D+1))
      (fun i _ => pow_nonneg hz i)

/-- Exponential tilting bounds the finite count by the product of geometric
series for the individual jets. -/
theorem tilted_count (n m D : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    log (monomials n m D).card ≤ θ*D + ∑ j : Jet n m D, -log (1-exp (-θ*jetWeight j)) := by
  classical
  let q (j : Jet n m D) := exp (-θ * jetWeight j)
  have hq1 (j : Jet n m D) : q j < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hθ)
      (by unfold jetWeight; positivity))
  have heval (ν : Jet n m D → Fin (D+1)) :
      exp (-θ * monomialWeight ν) = ∏ j, q j ^ (ν j : ℕ) := by
    unfold monomialWeight
    push_cast
    rw [mul_sum, Real.exp_sum]
    apply prod_congr rfl
    intro j _
    change _ = exp (-θ * jetWeight j) ^ (ν j : ℕ)
    rw [← exp_nat_mul]
    congr 1
    ring
  have lower : (monomials n m D).card * exp (-θ*D) ≤ ∑ ν : Jet n m D → Fin (D+1), ∏ j, q j ^ (ν j : ℕ) := by
    calc
      _ = ∑ _ν ∈ monomials n m D, exp (-θ*D) := by simp
      _ ≤ ∑ ν ∈ monomials n m D, exp (-θ*monomialWeight ν) := by
        apply sum_le_sum
        intro ν hν
        apply exp_le_exp.mpr
        apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hθ.le)
        exact_mod_cast (mem_filter.mp hν).2
      _ ≤ ∑ ν, exp (-θ*monomialWeight (n:=n) (m:=m) (D:=D) ν) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (exp_pos _).le)
      _ = _ := sum_congr rfl (fun ν _ => heval ν)
  have upper : (∑ ν : Jet n m D → Fin (D+1), ∏ j, q j ^ (ν j : ℕ)) ≤
      ∏ j, (1-q j)⁻¹ := by
    rw [← Fintype.prod_sum (fun (j : Jet n m D) (k : Fin (D+1)) => q j ^ (k:ℕ))]
    apply Finset.prod_le_prod
    · exact fun j _ => sum_nonneg fun i _ => pow_nonneg (exp_pos _).le _
    · exact fun j _ => geom_cap D (exp_pos _).le (hq1 j)
  have hc : (0:ℝ) < (monomials n m D).card := by exact_mod_cast (monomials_nonempty n m D).card_pos
  have hlog := log_le_log (mul_pos hc (exp_pos _)) (lower.trans upper)
  rw [log_mul hc.ne' (exp_pos _).ne', log_exp,
    log_prod (fun j _ => inv_ne_zero (sub_pos.mpr (hq1 j)).ne')] at hlog
  simp only [log_inv] at hlog
  change log ↑(monomials n m D).card ≤ θ*D + ∑ j, -log (1-q j)
  linarith

/-- The multiindex sum factorizes in n independent directions. Bounding each
finite geometric series by its infinite sum is uniform in the jet cutoff. -/
theorem jet_laplace (n m D : ℕ) {x : ℝ} (hx : 0 < x) :
    ∑ j : Jet n m D, exp (-x*jetWeight j) ≤
      (n : ℝ)*(m+1)*exp (-x)*((1-exp (-x))⁻¹)^n := by
  classical
  let q := exp (-x)
  have fact (β : Fin n → Fin (D+1)) :
      exp (-x * ((1 : ℝ) + ∑ i, (β i : ℝ))) = q * ∏ i, q^(β i : ℕ) := by
    unfold q
    rw [mul_add, mul_one, exp_add, mul_sum, Real.exp_sum]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [← exp_nat_mul]
    congr 1
    ring
  have sep : (∑ β : Fin n → Fin (D+1), ∏ j, q^(β j : ℕ)) = (∑ k : Fin (D+1), q^(k:ℕ))^n := by
    simpa using (Fintype.sum_pow (fun k : Fin (D+1) => q^(k:ℕ)) n).symm
  have H : (∑ j : Jet n m D, exp (-x*jetWeight j)) =
      (n:ℝ)*(m+1)*q*(∑ k : Fin (D+1), q^(k:ℕ))^n := by
    simp only [Fintype.sum_prod_type, jetWeight, Nat.cast_add, Nat.cast_one, Nat.cast_sum, fact,
      ← mul_sum, sep, card_univ, Fintype.card_fin, sum_const,
      nsmul_eq_mul]
    ring
  rw [H]
  apply mul_le_mul_of_nonneg_left _ (by dsimp [q]; positivity)
  exact pow_le_pow_left₀ (sum_nonneg fun i _ => pow_nonneg (exp_pos _).le _)
    (geom_cap D (exp_pos _).le (exp_lt_one_iff.mpr (neg_neg_of_pos hx))) n

/-- Distribute the exponential factor over the n geometric series before
using exp(y) ≥ 1+y. This gives x^(-n) for every x>0, including x>1. -/
theorem geometric_prefactor {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    exp (-x) * ((1-exp (-x))⁻¹)^n ≤ ((n : ℝ)/x)^n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let y := x/n
  have hy : 0 < y := div_pos hx hn'
  have hyx : y ≤ x := div_le_self hx.le (by exact_mod_cast hn)
  have h1 : y * exp (-y) ≤ 1 - exp (-x) := by
    have he : exp y * exp (-y) = 1 := by rw [← exp_add]; simp
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp y) (exp_pos (-y)).le
    have hxy : exp (-x) ≤ exp (-y) := exp_le_exp.mpr (neg_le_neg hyx)
    nlinarith only [he, hh, hxy]
  have hbase : exp (-y) * (1-exp (-x))⁻¹ ≤ (n:ℝ)/x := by
    rw [← div_eq_mul_inv]
    apply (div_le_div_iff₀ (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hx))) hx).mpr
    have := mul_le_mul_of_nonneg_left h1 hn'.le
    dsimp [y] at this
    field_simp at this
    nlinarith [this]
  have heq : exp (-x) = exp (-y)^n := by
    rw [← exp_nat_mul]; congr 1
    dsimp [y]
    field_simp
  nth_rw 1 [heq]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (exp_pos _).le
    (inv_nonneg.mpr (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hx.le))))) hbase n

def countConstant (n m : ℕ) : ℝ :=
  (n:ℝ)*(m+1)*(n:ℝ)^n * ∑' k : ℕ, 1 / ((k:ℝ)+1)^(n+1)

theorem countConstant_nonneg (n m : ℕ) : 0 ≤ countConstant n m := by
  unfold countConstant
  positivity

theorem log_count_free {n : ℕ} (hn : 0 < n) (m D : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    log (monomials n m D).card ≤ θ*D + countConstant n m / θ^n := by
  let q (j : Jet n m D) := exp (-θ*jetWeight j)
  have hq (j : Jet n m D) : |q j| < 1 := by
    rw [abs_of_pos (exp_pos _)]
    exact exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hθ) (by unfold jetWeight; positivity))
  have hs := hasSum_sum (s := (univ : Finset (Jet n m D)))
    (fun j _ => hasSum_pow_div_log_of_abs_lt_one (hq j))
  let C := (n:ℝ)*(m+1)*(n:ℝ)^n / θ^n
  have hinv : Summable (fun k : ℕ => 1 / ((k:ℝ)+1)^(n+1)) := by
    simpa using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr
      (show 1 < n+1 by omega))
  have hcmp (k : ℕ) :
      (∑ j : Jet n m D, (q j)^(k+1) / (k+1)) ≤ C * (1 / ((k:ℝ)+1)^(n+1)) := by
    let z := (k:ℝ)+1
    have hz : 0 < z := by dsimp [z]; positivity
    have hx : 0 < θ*z := mul_pos hθ hz
    have htilt (j : Jet n m D) : (q j)^(k+1) = exp (-(θ*z)*jetWeight j) := by
      rw [← exp_nat_mul]; dsimp [z]; push_cast; congr 1; ring
    simp_rw [htilt]
    rw [← sum_div]
    calc
      _ ≤ (n:ℝ)*(m+1) * (exp (-(θ*z)) * ((1-exp (-(θ*z)))⁻¹)^n) / z := by
        apply div_le_div_of_nonneg_right _ hz.le
        simpa [mul_assoc] using jet_laplace n m D hx
      _ ≤ (n:ℝ)*(m+1) * ((n:ℝ)/(θ*z))^n / z := by
        gcongr
        exact geometric_prefactor hn hx
      _ = _ := by
        change _ = C * (1/z^(n+1))
        dsimp only [C]
        rw [div_pow, mul_pow, pow_succ]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
  have hu := hasSum_le hcmp hs (hinv.hasSum.mul_left C)
  apply (tilted_count n m D hθ).trans
  apply add_le_add_right
  change (∑ j : Jet n m D, -log (1-q j)) ≤ _
  calc
    _ ≤ C * ∑' k : ℕ, 1/((k:ℝ)+1)^(n+1) := hu
    _ = _ := by unfold C countConstant; ring

/-- The sharp exponent of the jet-monomial count in equation (upper-count).
The constant is independent of the Taylor order p. -/
theorem log_jet_count {n : ℕ} (hn : 0 < n) (m : ℕ) {p : ℕ} (hp : 0 < p) :
    log (monomials n m (2*p)).card ≤ (2 + countConstant n m) *
      (p:ℝ)^((n:ℝ)/(n+1)) := by
  let a := 1 / ((n:ℝ)+1)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have ha : 0 < (p:ℝ)^a := rpow_pos_of_pos hp' _
  have ha' : (p:ℝ) / (p:ℝ)^a = (p:ℝ)^((n:ℝ)/(n+1)) := by
    nth_rw 1 [← Real.rpow_one (p:ℝ)]
    rw [← Real.rpow_sub hp']
    congr 1
    dsimp [a]
    field_simp
    ring
  have hb : ((p:ℝ)^a)^n = (p:ℝ)^((n:ℝ)/(n+1)) := by
    rw [← Real.rpow_mul_natCast hp'.le]
    congr 1; dsimp [a]; ring
  have h := log_count_free hn m (2*p) (inv_pos.mpr ha)
  push_cast at h
  apply h.trans_eq
  rw [inv_pow, div_inv_eq_mul, hb]
  have hfirst : ((p:ℝ)^a)⁻¹ * (2*p) = 2*(p:ℝ)^((n:ℝ)/(n+1)) := by
    rw [← ha']; ring
  rw [hfirst]
  ring

end PredictiveMemory.Upper
