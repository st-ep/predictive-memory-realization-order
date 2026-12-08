import PredictiveMemory.BPhysicalGevrey
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Nat.Choose.Sum

/-! A normalized compactly supported density and its transition function,
with explicit quantitative bounds of the same Gevrey order. -/
noncomputable section
open Set Real MeasureTheory Finset
namespace PredictiveMemory.BPhysical.Gevrey

def order (p : ℕ) := 1+((2*p+1:ℕ):ℝ)⁻¹
def bump (p : ℕ) (x : ℝ) := flat p x*flat p (1-x)
def bumpMass (p : ℕ) := ∫ x in (0:ℝ)..1, bump p x
def step (p : ℕ) (x : ℝ) := (∫ y in (0:ℝ)..x, bump p y)/(bumpMass p)

theorem bump_smooth (p : ℕ) : ContDiff ℝ (↑(⊤:ℕ∞) : WithTop ℕ∞) (bump p) :=
  (smooth p).mul ((smooth p).comp (contDiff_const.sub contDiff_id))

theorem bump_zero (p : ℕ) {x : ℝ} (hx : x ∉ Set.Ioo (0:ℝ) 1) : bump p x = 0 := by
  by_cases h : x ≤ 0
  · simp [bump,nonpos p h]
  · have h' : 1 ≤ x := le_of_not_gt (fun hh => hx ⟨lt_of_not_ge h,hh⟩)
    simp [bump,nonpos p (sub_nonpos.mpr h')]

theorem bump_nonneg (p : ℕ) (x : ℝ) : 0 ≤ bump p x :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

theorem mass_pos (p : ℕ) : 0 < bumpMass p := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on ((bump_smooth p).continuous.intervalIntegrable ..) _ zero_lt_one
  intro x hx
  rw [bump,positive p hx.1,positive p (sub_pos.mpr hx.2)]
  positivity

theorem step_hasDerivAt (p : ℕ) (x : ℝ) : HasDerivAt (step p) (bump p x/bumpMass p) x := by
  have h := (bump_smooth p).continuous
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 x)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).div_const _

theorem step_smooth (p : ℕ) : ContDiff ℝ (↑(⊤:ℕ∞) : WithTop ℕ∞) (step p) := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun x => (step_hasDerivAt p x).differentiableAt,(funext fun x => (step_hasDerivAt p x).deriv) ▸
    (bump_smooth p).div_const _⟩

theorem step_zero (p : ℕ) {x : ℝ} (hx : x ≤ 0) : step p x = 0 := by
  have eq : (∫ y in (0:ℝ)..x, bump p y) = 0 := by
    trans ∫ _y in (0:ℝ)..x, (0:ℝ)
    · apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_ge hx] at hy
      exact bump_zero p fun hh => hh.1.not_ge hy.2
    · simp
  simp [step,eq]

theorem step_one (p : ℕ) {x : ℝ} (hx : 1 ≤ x) : step p x = 1 := by
  have eq : (∫ y in (1:ℝ)..x, bump p y) = 0 := by
    trans ∫ _y in (1:ℝ)..x, (0:ℝ)
    · apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hx] at hy
      exact bump_zero p fun hh => hh.2.not_ge hy.1
    · simp
  unfold step bumpMass
  rw [← intervalIntegral.integral_add_adjacent_intervals ((bump_smooth p).continuous.intervalIntegrable 0 1)
    ((bump_smooth p).continuous.intervalIntegrable 1 x),eq,add_zero]
  exact div_self (mass_pos p).ne'

theorem step_box (p : ℕ) (x : ℝ) : step p x ∈ Icc (0:ℝ) 1 := by
  by_cases h0 : x ≤ 0
  · rw [step_zero p h0]; exact ⟨le_rfl,zero_le_one⟩
  by_cases h1 : 1 ≤ x
  · rw [step_one p h1]; exact ⟨zero_le_one,le_rfl⟩
  unfold step
  exact ⟨div_nonneg (intervalIntegral.integral_nonneg_of_forall (le_of_not_ge h0) (bump_nonneg p)) (mass_pos _).le,
    (div_le_one (mass_pos _)).mpr (intervalIntegral.integral_mono_interval le_rfl (le_of_not_ge h0) (le_of_not_ge h1)
      (Filter.Eventually.of_forall (bump_nonneg p)) ((bump_smooth p).continuous.intervalIntegrable ..))⟩

/-- Leibniz' rule retains the derivative order. -/
theorem mul_bound {σ A B C D : ℝ} (hσ : 0 ≤ σ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    {f g : ℝ → ℝ} (x : ℝ) (n : ℕ) (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (hf' : ∀ i ≤ n, ‖iteratedDeriv i f x‖ ≤ A*B^i*(i.factorial:ℝ)^σ)
    (hg' : ∀ i ≤ n, ‖iteratedDeriv i g x‖ ≤ C*D^i*(i.factorial:ℝ)^σ) :
    ‖iteratedDeriv n (f*g) x‖ ≤ (A*C)*(2*max B D)^n*(n.factorial:ℝ)^σ := by
  let M := max B D
  have hM : 0 ≤ M := hB.trans (le_max_left ..)
  rw [iteratedDeriv_mul hf hg]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ i ∈ range (n+1), (n.choose i:ℝ)*((A*C)*M^n*(n.factorial:ℝ)^σ) := by
      apply sum_le_sum
      intro i hi
      have h := Nat.le_of_lt_succ (mem_range.mp hi)
      have hprod : (i.factorial:ℝ)*(n-i).factorial ≤ n.factorial := by
        exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial h)
      have hjet := mul_le_mul (hf' i h) (hg' (n-i) (Nat.sub_le n i)) (norm_nonneg _) (by positivity)
      rw [norm_mul,norm_mul,Real.norm_natCast,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply hjet.trans
      have hbd : B^i*D^(n-i) ≤ M^n := by
        rw [show M^n = M^i*M^(n-i) by rw [←pow_add,Nat.add_sub_of_le h]]
        exact mul_le_mul (pow_le_pow_left₀ hB (le_max_left ..) _) (pow_le_pow_left₀ hD (le_max_right ..) _) (by positivity) (by positivity)
      have hff := Real.rpow_le_rpow (by positivity) hprod hσ
      rw [mul_rpow (by positivity) (by positivity)] at hff
      calc
        _ = (A*C)*(B^i*D^(n-i))*((i.factorial:ℝ)^σ*((n-i).factorial:ℝ)^σ) := by ring
        _ ≤ _ := by gcongr
    _ = _ := by
      rw [←sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
      dsimp [M]
      ring

theorem bump_bound (p : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ n x, ‖iteratedDeriv n (bump p) x‖ ≤ C^n*(n.factorial:ℝ)^(order p) := by
  obtain ⟨C,hC,h⟩ := derivative_bound p
  refine ⟨2*C,by positivity,?_⟩
  intro n x
  have hs : ContDiff ℝ n (flat p) := (smooth p).of_le (WithTop.coe_le_coe.mpr le_top)
  have hdiff : ContDiff ℝ n (fun t : ℝ => flat p (1-t)) := hs.comp (contDiff_const.sub contDiff_id)
  have hj (j : ℕ) : ‖iteratedDeriv j (fun t : ℝ => flat p (1-t)) x‖ ≤ C^j*(j.factorial:ℝ)^(order p) := by
    rw [iteratedDeriv_comp_const_sub]
    dsimp only
    rw [smul_eq_mul,norm_mul,norm_pow]
    simpa [order] using h j (1-x)
  exact (mul_bound (σ:=order p) (by unfold order; positivity) zero_le_one hC.le zero_le_one hC.le x n hs.contDiffAt
    hdiff.contDiffAt (fun i _ => by simpa [order] using h i x) (fun i _ => by simpa using hj i)).trans_eq (by simp)

/-- The plateau step has the same Fourier-decay derivative order as the density. -/
theorem step_bound (p : ℕ) : ∃ A ≥ (1:ℝ), ∃ B ≥ (1:ℝ), ∀ n x,
    ‖iteratedDeriv n (step p) x‖ ≤ A*B^n*(n.factorial:ℝ)^(order p) := by
  obtain ⟨C,hC,h⟩ := bump_bound p
  refine ⟨max 1 (bumpMass p)⁻¹,le_max_left ..,max 1 C,le_max_left ..,?_⟩
  intro n x
  cases n with
  | zero =>
    simp only [iteratedDeriv_zero,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,one_rpow,Real.norm_eq_abs]
    rw [abs_of_nonneg (step_box p x).1]
    exact (step_box p x).2.trans (le_max_left ..)
  | succ n =>
    rw [iteratedDeriv_succ',show deriv (step p) = fun y => bump p y*(bumpMass p)⁻¹ by
      ext y; rw [(step_hasDerivAt p y).deriv,div_eq_mul_inv],iteratedDeriv_mul_const_field,
      norm_mul,Real.norm_of_nonneg (inv_pos.mpr (mass_pos p)).le]
    have hB : C^n ≤ (max 1 C)^(n+1) :=
      (pow_le_pow_left₀ hC.le (le_max_right ..) n).trans (pow_le_pow_right₀ (le_max_left ..) (Nat.le_succ n))
    have hf : (n.factorial:ℝ) ≤ (n+1).factorial := by exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    apply (mul_le_mul_of_nonneg_right (h n x) (inv_pos.mpr (mass_pos p)).le).trans
    rw [mul_comm _ (bumpMass p)⁻¹,←mul_assoc]
    exact mul_le_mul (mul_le_mul (le_max_right ..) hB (by positivity) (by positivity))
      (rpow_le_rpow (by positivity) hf (by unfold order; positivity)) (by positivity) (by positivity)

end PredictiveMemory.BPhysical.Gevrey
