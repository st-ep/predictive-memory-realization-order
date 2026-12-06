import PredictiveMemory.UpperCount
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Dimension and truncation estimates for the parameter choice in Section 4. -/

noncomputable section
open Real Filter
open scoped Topology

namespace PredictiveMemory.Upper

def α (n : ℕ) : ℝ := (n:ℝ)/(2*n+1)
def β (n : ℕ) : ℝ := 1-α n
def κ (n : ℕ) : ℝ := (n:ℝ)/(n+1)

theorem exponents {n : ℕ} (hn : 0<n) :
    0<α n ∧ α n<1 ∧ 0<β n ∧ β n≤1 ∧ 0<κ n ∧ β n*κ n=α n := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have ha : 0 < α n := div_pos hn' (by positivity)
  have hb : α n < 1 := (div_lt_one (by positivity : 0<(2*(n:ℝ)+1))).mpr (by linarith)
  refine ⟨ha, hb, by unfold β; linarith, by unfold β; linarith, div_pos hn' (by positivity), ?_⟩
  unfold α β κ
  unfold α
  field_simp
  ring

def H (L : ℝ) := 16*(L+1)
def M (n : ℕ) (L : ℝ) := ⌈2*H L*exp (L^α n)⌉₊
def degree (n : ℕ) (L : ℝ) := ⌈4*L^β n⌉₊
def Δ (n : ℕ) (L : ℝ) := 2*H L / M n L

/-- Three banks, a clock, the derivative multiindex, and all jet monomials. -/
def registers (n m : ℕ) (L : ℝ) : ℕ :=
  1 + 3 * M n L * (2*degree n L+1)^n * (monomials n m (2*degree n L)).card

private theorem degree_bounds {n : ℕ} (hn : 0<n) {L : ℝ} (hL : 1 ≤ L) :
    4*L^β n ≤ (degree n L : ℝ) ∧ (degree n L : ℝ) ≤ 5*L^β n := by
  have h := Real.one_le_rpow hL (exponents hn).2.2.1.le
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*L^β n)).le.trans (by linarith)⟩

private theorem blocks_bound {n : ℕ} {L : ℝ} (hL : 1 ≤ L) :
    1 ≤ (M n L:ℝ) ∧ (M n L:ℝ) ≤ 65*L*exp (L^α n) := by
  have h1 : 1 ≤ exp (L^α n) := Real.one_le_exp (rpow_nonneg (by linarith) _)
  have hle : 2*H L*exp (L^α n) ≤ (M n L:ℝ) := Nat.le_ceil _
  have hH : 1 ≤ H L := by unfold H; linarith
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ H L by linarith)], ?_⟩
  have hc := (Nat.ceil_lt_add_one (show 0 ≤ 2*H L*exp (L^α n) by positivity)).le
  change (⌈2*H L*exp (L^α n)⌉₊ : ℝ) ≤ _
  apply hc.trans
  unfold H
  nlinarith [mul_le_mul_of_nonneg_right hL (exp_pos (L^α n)).le]

private theorem small_cell {n : ℕ} {L : ℝ} (hL : 1 ≤ L) :
    0 < Δ n L ∧ Δ n L ≤ exp (-(L^α n)) := by
  have hM : 0 < (M n L:ℝ) := lt_of_lt_of_le zero_lt_one (blocks_bound (n:=n) hL).1
  have hH : 0 < H L := by unfold H; linarith
  refine ⟨div_pos (by positivity) hM, ?_⟩
  change 2*H L / (M n L:ℝ) ≤ _
  rw [exp_neg, ← one_div]
  exact (div_le_div_iff₀ hM (exp_pos _)).mpr (by simpa using Nat.le_ceil (2*H L*exp (L^α n)))

private theorem ceil_degree_pos {n : ℕ} (hn : 0<n) {L : ℝ} (hL : 1≤L) : 0 < degree n L := by
  have h := (degree_bounds hn hL).1
  have hp : 0 < (degree n L:ℝ) := lt_of_lt_of_le (by positivity) h
  exact_mod_cast hp

theorem register_growth {n : ℕ} (hn : 0<n) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L →
      log (1+(registers n m L:ℝ)) ≤ C*L^α n := by
  let K := countConstant n m
  let C := log 5 + log 65 + 1 + 1/α n + n*(log 11 + 1/α n) + (2+K)*5^κ n
  have hα := (exponents hn).1
  have hh := (exponents hn).2.2
  have hk := countConstant_nonneg n m
  refine ⟨C, ?_, ?_⟩
  · have h5 : 0 ≤ log 5 := log_nonneg (by norm_num)
    have h65 : 0 ≤ log 65 := log_nonneg (by norm_num)
    have h11 : 0 ≤ log 11 := log_nonneg (by norm_num)
    have hk' : 0 ≤ K := hk
    dsimp only [C]
    positivity
  intro L hL
  have hL' : 0<L := lt_of_lt_of_le zero_lt_one hL
  let a := L^α n
  let p := degree n L
  let B := (monomials n m (2*p)).card
  have ha : 1 ≤ a := Real.one_le_rpow hL hα.le
  have hβ : 1 ≤ L^β n := Real.one_le_rpow hL hh.1.le
  have hM := blocks_bound (n:=n) hL
  have hMp : 0 < (M n L:ℝ) := zero_lt_one.trans_le hM.1
  have hp := degree_bounds hn hL
  have hp0 : 0 < p := ceil_degree_pos hn hL
  have hb : 1 ≤ (B:ℝ) := by exact_mod_cast (monomials_nonempty n m (2*p)).card_pos
  have hlog : log L ≤ a/α n := log_le_rpow_div hL'.le hα
  simp only [div_eq_mul_inv] at hlog
  have hMlog : log (M n L:ℝ) ≤ (log 65 + 1/α n + 1)*a := by
    have h := log_le_log hMp hM.2
    rw [log_mul (by positivity) (exp_pos _).ne', log_exp, log_mul (by norm_num) hL'.ne'] at h
    have h65 : 0 ≤ log 65 := log_nonneg (by norm_num)
    change _ ≤ log 65 + log L + a at h
    simp only [one_div]
    nlinarith [mul_le_mul_of_nonneg_left ha h65, hlog]
  have hdot : (2*(p:ℝ)+1) ≤ 11*L^β n := by dsimp [p]; linarith [hp.2]
  have hplog : log (2*(p:ℝ)+1) ≤ (log 11 + 1/α n)*a := by
    have h := log_le_log (by positivity : 0 < 2*(p:ℝ)+1) hdot
    rw [log_mul (by norm_num) (rpow_pos_of_pos hL' _).ne', log_rpow hL'] at h
    have hl := mul_le_mul_of_nonneg_right hh.2.1 (log_nonneg hL)
    have h11 : 0≤log 11 := log_nonneg (by norm_num)
    simp only [one_div]
    nlinarith [mul_le_mul_of_nonneg_left ha h11, hlog]
  have hpPow : (p:ℝ)^κ n ≤ 5^κ n*a := by
    have h := rpow_le_rpow (Nat.cast_nonneg p) hp.2 hh.2.2.1.le
    simpa only [mul_rpow (by norm_num : (0:ℝ)≤5) (rpow_nonneg hL'.le _),
      ← rpow_mul hL'.le, hh.2.2.2] using h
  have hBlog := (log_jet_count hn m hp0).trans
    (mul_le_mul_of_nonneg_left hpPow (by linarith : 0 ≤ 2+K))
  have hpp : 1 ≤ (2*(p:ℝ)+1)^n := one_le_pow₀ (by linarith [show (0:ℝ) ≤ p by positivity] : 1 ≤ 2*(p:ℝ)+1)
  have hprod : 1 ≤ (M n L:ℝ) * (2*(p:ℝ)+1)^n * (B:ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM.1 hpp) hb
  have hr : 1+(registers n m L:ℝ) ≤ 5*(M n L:ℝ)*(2*(p:ℝ)+1)^n*(B:ℝ) := by
    simp only [registers, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    change 1+(1+3*(M n L:ℝ)*(2*(p:ℝ)+1)^n*(B:ℝ)) ≤ _
    nlinarith only [hprod]
  have htop := log_le_log (by positivity : 0 < 1+(registers n m L:ℝ)) hr
  rw [log_mul (by positivity) (by linarith), log_mul (by positivity) (by positivity),
    log_mul (by norm_num) hMp.ne', log_pow] at htop
  change log (1+(registers n m L:ℝ)) ≤ C*a
  have h5 : 0 ≤ log 5 := log_nonneg (by norm_num)
  dsimp only [C]
  nlinarith only [htop,hMlog,mul_le_mul_of_nonneg_left hplog (Nat.cast_nonneg n),
    hBlog,mul_le_mul_of_nonneg_left ha h5]

/-- With the same integer block count and degree, the paper's ideal-window
error consumes at most half the prescribed tolerance on the entire tail. -/
theorem truncation_budget {n : ℕ} (hn : 0<n) {C : ℝ} (hC : 0<C) :
    ∀ᶠ L : ℝ in atTop,
      C*(exp (-(H L)/4) + M n L*(C*Δ n L)^(degree n L + 1)) ≤ exp (-L)/2 := by
  have hα := (exponents hn).1
  have hβ := (exponents hn).2.2.1
  have Hlog := Real.isLittleO_log_id_atTop.bound (show (0:ℝ)<1/8 by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ), Hlog,
    (tendsto_rpow_atTop hβ).eventually (eventually_ge_atTop (8:ℝ)),
    (tendsto_rpow_atTop hα).eventually (eventually_ge_atTop (2*log C)),
    eventually_ge_atTop (8*log 65), eventually_ge_atTop (2*log (4*C))] with L hL hlog h8 hθ h65 hsmall
  have hL' : 0 < L := zero_lt_one.trans_le hL
  let a := L^α n
  have ha : 0 < a := rpow_pos_of_pos hL' _
  have hprod : a * L^β n = L := by
    rw [← rpow_add hL', show α n + β n = 1 by unfold β; ring, rpow_one]
  have hθsmall : 8*a ≤ L := by nlinarith [mul_le_mul_of_nonneg_left h8 ha.le]
  have cell := small_cell (n:=n) hL
  have hcell : C*Δ n L ≤ exp (-a/2) := by
    apply (mul_le_mul_of_nonneg_left cell.2 hC.le).trans
    calc
      _ = exp (log C-a) := by rw [exp_sub, exp_log hC, exp_neg, div_eq_mul_inv]
      _ ≤ _ := exp_le_exp.mpr (by change 2*log C ≤ a at hθ; linarith)
  have hpow : (C*Δ n L)^(degree n L+1) ≤ exp (-2*L) := by
    apply (pow_le_pow_left₀ (mul_nonneg hC.le cell.1.le) hcell _).trans
    rw [← exp_nat_mul]
    apply exp_le_exp.mpr
    push_cast
    have hp := mul_le_mul_of_nonneg_right (degree_bounds hn hL).1 ha.le
    nlinarith only [hp, hprod, ha]
  have hm := blocks_bound (n:=n) hL
  have hm' : 0 < (M n L:ℝ) := zero_lt_one.trans_le hm.1
  have hMlog := log_le_log hm' hm.2
  rw [log_mul (by positivity) (exp_pos _).ne', log_exp, log_mul (by norm_num) hL'.ne'] at hMlog
  have hlog' : log L ≤ L/8 := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hL), id_eq,
      abs_of_pos hL', one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using hlog
  have hMsmall : (M n L:ℝ) ≤ exp (L/2) := (log_le_iff_le_exp hm').mp (by
    change log ↑(M n L) ≤ log 65 + log L + a at hMlog
    linarith)
  have hmerr : (M n L:ℝ)*(C*Δ n L)^(degree n L+1) ≤ exp (-3*L/2) := by
    calc
      _ ≤ exp (L/2)*exp (-2*L) := mul_le_mul hMsmall hpow
        (pow_nonneg (mul_nonneg hC.le cell.1.le) _) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  have hrest : exp (-(H L)/4) ≤ exp (-3*L/2) := exp_le_exp.mpr (by unfold H; linarith)
  have hterm : (4*C)*exp (-3*L/2) ≤ exp (-L) := by
    calc
      _ = exp (log (4*C) + -3*L/2) := by rw [exp_add, exp_log (by positivity)]
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hrest hmerr) hC.le, hterm]

/-- Storing the matrix of left differentiation on coordinate and jet features
also has the claimed logarithmic growth rate. -/
def matrixRegisters (n m : ℕ) (L : ℝ) : ℕ :=
  1 + 3*M n L*(n+(monomials n m (2*degree n L)).card)^2

theorem matrix_register_growth {n : ℕ} (hn : 0<n) (m : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ L : ℝ, 1≤L →
      log (1+(matrixRegisters n m L:ℝ)) ≤ C*L^α n := by
  obtain ⟨C,hC,h⟩ := register_growth hn m
  let c : ℝ := 5*((n:ℝ)+1)^2
  have hc : 1 ≤ c := by dsimp [c]; nlinarith [Nat.cast_nonneg (α:=ℝ) n, sq_nonneg (n:ℝ)]
  refine ⟨log c+3*C, by linarith [log_nonneg hc], ?_⟩
  intro L hL
  let R := registers n m L
  let b := (monomials n m (2*degree n L)).card
  have hb : 1 ≤ b := (monomials_nonempty _ _ _).card_pos
  have hM : 1 ≤ M n L := by exact_mod_cast (blocks_bound (n:=n) hL).1
  have hdb : 1 ≤ (2*degree n L+1)^n := Nat.one_le_pow _ _ (by omega)
  have hprod : 3*M n L*b ≤ R := by
    unfold R registers
    dsimp [b]
    nlinarith only [Nat.mul_le_mul_left (3*M n L*(monomials n m (2*degree n L)).card) hdb]
  have hbr : b ≤ 1+R := by nlinarith only [hprod,Nat.mul_le_mul_right b hM]
  have hmr : 3*M n L ≤ 1+R := by nlinarith only [hprod,Nat.mul_le_mul_left (3*M n L) hb]
  have hnb : n+b ≤ (n+1)*(1+R) := by nlinarith [hbr]
  have hdom : 1+matrixRegisters n m L ≤ (5*(n+1)^2)*(1+R)^3 := by
    change 1+(1+3*M n L*(n+b)^2) ≤ _
    nlinarith only [Nat.mul_le_mul hmr (Nat.pow_le_pow_left hnb 2),
      Nat.one_le_pow 3 (1+R) (by omega), Nat.one_le_pow 2 (n+1) (by omega),
      Nat.mul_le_mul (Nat.one_le_pow 2 (n+1) (by omega)) (Nat.one_le_pow 3 (1+R) (by omega))]
  have hd : 1+(matrixRegisters n m L:ℝ) ≤ c*(1+(R:ℝ))^3 := by dsimp only [c]; exact_mod_cast hdom
  have hl := log_le_log (by positivity : 0<1+(matrixRegisters n m L:ℝ)) hd
  rw [log_mul (by linarith : c ≠ 0) (by positivity), log_pow] at hl
  have ha := one_le_rpow hL (exponents hn).1.le
  dsimp only [R] at hl
  norm_num at hl
  nlinarith only [hl,h L hL,mul_le_mul_of_nonneg_left ha (log_nonneg hc)]

end PredictiveMemory.Upper
