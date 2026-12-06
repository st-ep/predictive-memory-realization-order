import PredictiveMemory.LowerFamilyBounds

/-! Uniform-in-degree word and near-origin estimates for all units and all selectors. -/
noncomputable section
open scoped BigOperators
open Finset Set Metric MvPolynomial
namespace PredictiveMemory.LowerFamily

private theorem const_le_base_pow (c k : ℕ) (hk : 1≤k) : c ≤ (k+1)^c :=
  (Nat.lt_two_pow_self (n:=c)).le.trans (Nat.pow_le_pow_left (by omega) _)

private def sizeBudget (n k : ℕ) : ℕ :=
  8*2^((2*(n+1)+4)*k) * ((128*(4*(n+1))^(n+1))^(k+k/4) *
    (((n+1)*(2+2*(k+k/4+1)))^(2*(n+1)*(k+k/4)+2*(n+1)+1) * 8))

private theorem absorb_size (n : ℕ) : ∃ C : ℕ, 1≤C ∧ ∀ k q : ℕ, 2≤k →
    q ≤ (k+k/4)*(n+2) + (1+(2*(n+1)*(k+k/4)+2*(n+1)+1)) →
    q ≤ C*k ∧ sizeBudget n k ≤ (k+1)^(C*k) ∧ sizeBudget n k*(4*q)^(2*q-1) ≤ (k+1)^(C*k) := by
  let A := 2*(n+1)+4
  let B := 128*(4*(n+1))^(n+1)
  let J := 4*(n+1)
  let H := 6*(n+1)+1
  let L := 10*(n+2)
  let D := 16+A+2*B+(J+1)*H
  let C := L+D+(4*L+1)*(2*L)
  refine ⟨C,by dsimp [C,D,L]; omega,?_⟩
  intro k q hk hlen
  have h1 : 1 ≤ k := by omega
  have hc (m : ℕ) : m ≤ (k+1)^m := const_le_base_pow m k h1
  have hpow {a d : ℕ} (h : a≤d) : (k+1)^a ≤ (k+1)^d := Nat.pow_le_pow_right (by omega) h
  have hnodes : 2*(n+1)*(k+k/4)+2*(n+1)+1 ≤ H*k := by
    dsimp [H]; have := Nat.mul_le_mul_left (2*(n+1)) (by omega : k+k/4 ≤ 2*k)
    have := Nat.mul_le_mul_left (2*(n+1)) h1; nlinarith
  have hlen' : q ≤ L*k := by
    dsimp [L]; have := Nat.mul_le_mul_right (n+2) (by omega : k+k/4 ≤ 2*k); dsimp [H] at hnodes; nlinarith
  have hnodebase : (n+1)*(2+2*(k+k/4+1)) ≤ (k+1)^(J+1) := calc
    _ ≤ J*(k+1) := by dsimp [J]; nlinarith [Nat.mul_le_mul_left (n+1) (by omega : 2+2*(k+k/4+1) ≤ 4*(k+1))]
    _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ (hc J)
  have budget : 8*2^(A*k) * (B^(k+k/4) * (((n+1)*(2+2*(k+k/4+1)))^(2*(n+1)*(k+k/4)+2*(n+1)+1) * 8)) ≤ (k+1)^(D*k) := calc
    _ ≤ ((k+1)^8*(k+1)^(A*k)) * (((k+1)^B)^(2*k) * (((k+1)^(J+1))^(H*k) * (k+1)^8)) := by
      apply Nat.mul_le_mul (Nat.mul_le_mul (hc 8) (Nat.pow_le_pow_left (by omega) _))
      apply Nat.mul_le_mul ((Nat.pow_le_pow_left (hc B) _).trans (Nat.pow_le_pow_right (by positivity) (by omega)))
      apply Nat.mul_le_mul _ (hc 8)
      exact (Nat.pow_le_pow_left hnodebase _).trans (Nat.pow_le_pow_right (by positivity) hnodes)
    _ ≤ _ := by
      simp only [← pow_mul,← pow_add]; apply hpow; dsimp [D]; nlinarith
  have hLle : L≤C := by dsimp [C]; omega
  have hDle : D≤C := by dsimp [C]; omega
  refine ⟨hlen'.trans (Nat.mul_le_mul_right k hLle),budget.trans (hpow (Nat.mul_le_mul_right k hDle)),?_⟩
  have hb : 4*q ≤ (k+1)^(4*L+1) := calc
    _ ≤ (4*L)*(k+1) := by nlinarith only [hlen']
    _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ (hc _)
  have he : 2*q-1 ≤ 2*L*k := by rw [Nat.mul_assoc]; omega
  have hn := (Nat.pow_le_pow_left hb (2*q-1)).trans (Nat.pow_le_pow_right (by positivity) he)
  apply (Nat.mul_le_mul budget hn).trans
  rw [← pow_mul,← pow_add]; apply hpow; dsimp [C]; nlinarith only

/-- One constant at each fixed local dimension suffices simultaneously for the selector's
word length, pulse coefficient cost and analytic norm on the unit polydisc. -/
theorem selector_scale (n : ℕ) : ∃ C : ℕ, 1 ≤ C ∧ ∀ k : ℕ, 2 ≤ k → ∀ b : Index n k,
    (LieExpr.select b).length ≤ C*k ∧ (LieExpr.select b).cost ≤ (k+1:ℝ)^(C*k) ∧
    ∀ (ξ : Units n k) (z : Coord ℂ n), ‖z‖ ≤ 1 → ‖evalField (selector ξ b) z‖ ≤ (k+1:ℝ)^(C*k) := by
  obtain ⟨C,hC,h⟩ := absorb_size n
  refine ⟨C,hC,?_⟩; intro k hk b
  have hh := h k _ hk (LieExpr.select_length b)
  have hc : (LieExpr.select b).cost ≤ sizeBudget n k := by
    simpa [amplitude,sizeBudget] using LieExpr.select_cost b
  refine ⟨hh.1, hc.trans (by exact_mod_cast hh.2.1),?_⟩
  intro ξ z hz; rw [← LieExpr.select_field]; apply (LieExpr.field_bound_unit (by omega) ξ _ z hz).trans
  apply (mul_le_mul_of_nonneg_right hc (pow_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) _)).trans
  exact_mod_cast hh.2.2

private theorem linear_small {n : ℕ} (c : ℝ) (hc : |c| ≤ 1) (z : Coord ℂ n) (i : Fin (n+1)) :
    ‖aeval z (atom 0 (Finsupp.single 0 1) c i)‖ ≤ ‖z‖ := by
  by_cases hi : i=0
  · subst i; simp [atom,aeval_monomial]; exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (norm_le_pi_norm _ _)
  · simp [atom,hi]

/-- The same polynomial radius and linear bound work for every β and every sign type.
The first coordinate has linear coefficient ξᵦ, and every other low-degree term vanishes. -/
theorem selector_near_origin (n : ℕ) : ∃ C : ℕ, 1≤C ∧ ∀ k : ℕ, 4≤k → ∀ (ξ : Units n k) (b : Index n k)
    (h : ℝ), 0<h → h ≤ ((k+1:ℝ)^C)⁻¹ → ∀ z : Coord ℂ n, ‖z‖ ≤ h → ‖evalField (selector ξ b) z‖ ≤ 2*h := by
  obtain ⟨D,hD,hsize⟩ := selector_scale n
  refine ⟨2*(D+1),by omega,?_⟩
  intro k hk ξ b h hp hsmall z hz
  let d := 2*k - (translations b).length
  have hl := translation_length b; have hd : degree (exponent b) ≤ k+k/4 := b.property.2.1
  have hdi : (d:ℤ) = 2*(k:ℤ)-(translations b).length := by dsimp [d]; omega
  have h2 : k ≤ 2*(d-1) := by dsimp [d]; omega
  have hbase : 1 ≤ (k+1:ℝ) := by simp
  have hh1 : h ≤ 1 := hsmall.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hbase))
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr; intro i
  let V := selector ξ b
  let L : Field n := atom 0 (Finsupp.single 0 1) (sign (ξ b))
  let p := V i-L i
  have vv : Vanishes d p := hdi ▸ selector_error (by omega) ξ b i
  have hv (w : Coord ℂ n) (hw : ‖w‖ ≤ 1) : ‖aeval w p‖ ≤ (k+1:ℝ)^((D+1)*k) := by
    unfold p; rw [map_sub]; apply (norm_sub_le _ _).trans
    have hV : ‖aeval w (V i)‖ ≤ (k+1:ℝ)^(D*k) := (norm_le_pi_norm (evalField V w) i).trans ((hsize k (by omega) b).2.2 ξ w hw)
    have hL := (linear_small (sign (ξ b)) (abs_sign (ξ b)).le w i).trans hw
    have hlarge := one_le_pow₀ (n:=D*k) hbase
    have hk2 : (2:ℝ) ≤ (k+1:ℝ)^k := calc
      _ ≤ (k+1:ℝ) := by exact_mod_cast (by omega : 2≤k+1)
      _ ≤ _ := by simpa using (pow_le_pow_right₀ hbase (by omega : 1≤k))
    rw [Nat.add_mul,Nat.one_mul,pow_add]; dsimp only [L]; nlinarith only [hV,hL,hlarge,mul_le_mul_of_nonneg_left hk2 (zero_le_one.trans hlarge)]
  have hn := LowerPulse.selector_radial_bound vv hp hh1 hv z hz
  simp only [div_one] at hn
  have hh : h^(d-1) * (k+1:ℝ)^((D+1)*k) ≤ 1 := by
    have hpos : 0 < (k+1:ℝ)^((2*(D+1))*(d-1)) := by positivity
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hsmall _) (by positivity)).trans
    rw [inv_pow,← pow_mul]; apply (inv_mul_le_one₀ hpos).mpr
    exact pow_le_pow_right₀ hbase (by nlinarith)
  have hdpos : 0<d := by omega
  have he := mul_le_mul_of_nonneg_right hh hp.le
  rw [← Nat.sub_add_cancel hdpos, pow_succ] at hn
  have lp := (linear_small (sign (ξ b)) (abs_sign (ξ b)).le z i).trans hz
  have dec : aeval z (V i) = aeval z p + aeval z (L i) := by simp [p]
  change ‖aeval z (V i)‖ ≤ 2*h; rw [dec]; apply (norm_add_le _ _).trans
  dsimp only [L] at *; nlinarith

end PredictiveMemory.LowerFamily
