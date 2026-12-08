import PredictiveMemory.BPhysicalPhaseWindow
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! A locally accurate, globally bounded polynomial approximation to a
Fourier phase. Using an amplified boundary window replaces the smooth
angular cutoff in Appendix I. -/

noncomputable section
open Finset Polynomial Real
namespace PredictiveMemory.BPhysical.PhaseWindow

private def affine (S : ℝ) : ℝ[X] := 1 - C (2/S)*X

def window (m j : ℕ) (S : ℝ) : ℝ[X] :=
  (boost j).comp ((discriminator m).comp (affine S))

theorem window_degree (m j : ℕ) (S : ℝ) :
    (window m j S).natDegree ≤ (2*j+1)*(2*m) := by
  have hd : (affine S).natDegree ≤ 1 := (natDegree_sub_le ..).trans (by
    apply max_le (by simp)
    exact natDegree_mul_le.trans (by simp))
  simp only [window,natDegree_comp]
  exact Nat.mul_le_mul (boost_degree _) (by simpa using Nat.mul_le_mul (discriminator_degree m) hd)

private theorem angular_mem {S x : ℝ} (hS : 0 < S) (hx : 0 ≤ x) (hx' : x ≤ S) :
    -1 ≤ (affine S).eval x ∧ (affine S).eval x ≤ 1 := by
  simp only [affine,eval_sub,eval_one,eval_mul,eval_C,eval_X]
  constructor
  · have h := (div_le_one hS).mpr hx'
    linarith only [show 2/S*x = 2*(x/S) by ring,h]
  · have h : 0 ≤ 2/S*x := by positivity
    linarith

private theorem window_eval (m j : ℕ) (S x : ℝ) :
    (window m j S).eval x = (boost j).eval ((discriminator m).eval ((affine S).eval x)) := by
  simp [window,eval_comp]

theorem window_range {m : ℕ} (hm : 1 ≤ m) (j : ℕ) {S x : ℝ} (hS : 0 < S)
    (hx : 0 ≤ x) (hx' : x ≤ S) :
    0 ≤ (window m j S).eval x ∧ (window m j S).eval x ≤ 1 := by
  rw [window_eval]
  obtain ⟨hl,hr⟩ := angular_mem hS hx hx'
  obtain ⟨hb,hb'⟩ := discriminator_range hm hl hr
  exact boost_range _ hb hb'

theorem window_near {m : ℕ} (hm : 1 ≤ m) (j : ℕ) {S x : ℝ} (hS : 0 < S)
    (hx : 0 ≤ x) (hx' : x ≤ S) (hsmall : (m:ℝ)*sqrt (4*x/S) ≤ 1/32) :
    1-(window m j S).eval x ≤ (1/4:ℝ)^j := by
  rw [window_eval]
  obtain ⟨hl,hr⟩ := angular_mem hS hx hx'
  apply boost_high _ _ (discriminator_range hm hl hr).2
  apply discriminator_near hm hl hr
  convert hsmall using 3
  simp [affine]; ring

theorem window_far {m : ℕ} (hm : 1 ≤ m) (j : ℕ) {S x : ℝ} (hS : 0 < S)
    (hx : 0 ≤ x) (hx' : x ≤ S) (hfar : 8 ≤ (m:ℝ)*sqrt (4*x/S)) :
    (window m j S).eval x ≤ (1/4:ℝ)^j := by
  rw [window_eval]
  obtain ⟨hl,hr⟩ := angular_mem hS hx hx'
  apply boost_low _ (discriminator_range hm hl hr).1
  apply discriminator_far hm hl hr
  convert hfar using 3
  simp [affine]; ring

def phaseTaylor (s : ℕ) (ω : ℝ) : ℂ[X] :=
  ∑ k ∈ range s, C ((Complex.I*(ω:ℂ))^k/k.factorial)*X^k

theorem taylor_degree (s : ℕ) (ω : ℝ) : (phaseTaylor s ω).natDegree ≤ s := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  exact natDegree_mul_le.trans (by simpa using (mem_range.mp hk).le)

private theorem taylor_eval (s : ℕ) (ω x : ℝ) : (phaseTaylor s ω).eval (x:ℂ) =
    ∑ k ∈ range s, (Complex.I*(ω:ℂ)*x)^k/k.factorial := by
  simp only [phaseTaylor,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]
  apply sum_congr rfl; intro k _
  rw [mul_pow]; ring

theorem exp_taylor_error (s : ℕ) (u : ℂ) :
    ‖Complex.exp u - ∑ k ∈ range s, u^k/k.factorial‖ ≤ (1/2:ℝ)^s*exp (2*‖u‖) := by
  have hsum := (NormedSpace.expSeries_div_hasSum_exp u).summable.sum_add_tsum_nat_add s
  rw [(NormedSpace.expSeries_div_hasSum_exp u).tsum_eq,← Complex.exp_eq_exp_ℂ] at hsum
  have hmajor := Real.summable_pow_div_factorial (2*‖u‖)
  have htail := (summable_nat_add_iff s).mpr hmajor
  have hb (k : ℕ) : ‖u^(k+s)/((k+s).factorial:ℂ)‖ ≤
      (1/2:ℝ)^s*((2*‖u‖)^(k+s)/(k+s).factorial) := by
    simp only [norm_div,norm_pow,Complex.norm_natCast,mul_pow,mul_div_assoc']
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have h2 : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
    rw [pow_add (2:ℝ),div_pow]
    field_simp
    simp only [one_pow,mul_one]
    nlinarith only [mul_le_mul_of_nonneg_right h2 (pow_nonneg (norm_nonneg u) (k+s))]
  have hp := htail.mul_left ((1/2:ℝ)^s)
  have hn := hp.of_nonneg_of_le (fun k => norm_nonneg (u^(k+s)/((k+s).factorial:ℂ))) hb
  rw [← hsum,add_sub_cancel_left]
  apply (norm_tsum_le_tsum_norm hn).trans
  apply (hn.tsum_mono hp hb).trans
  rw [tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := hmajor.sum_add_tsum_nat_add s
  have he := (NormedSpace.expSeries_div_hasSum_exp (2*‖u‖)).tsum_eq
  rw [← Real.exp_eq_exp_ℝ] at he
  rw [he] at h
  have h0 : 0 ≤ ∑ i ∈ range s, (2*‖u‖)^i / i.factorial := sum_nonneg (fun i _ => by positivity)
  linarith

theorem taylor_global (s : ℕ) (ω : ℝ) {x S : ℝ} (hx : 0 ≤ x) (hxS : x ≤ S) :
    ‖(phaseTaylor s ω).eval (x:ℂ)‖ ≤ s*(1+|ω| * S)^s := by
  rw [taylor_eval]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _k ∈ range s, (1+|ω| * S)^s := by
      apply sum_le_sum; intro k hk
      simp only [norm_div,norm_pow,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg hx,one_mul,Complex.norm_natCast]
      apply (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos k)).trans
      apply (pow_le_pow_left₀ (by positivity) (show |ω| * x ≤ 1+|ω| * S by nlinarith [mul_le_mul_of_nonneg_left hxS (abs_nonneg ω)]) k).trans
      apply pow_le_pow_right₀ _ (mem_range.mp hk).le
      nlinarith [mul_nonneg (abs_nonneg ω) (hx.trans hxS)]
    _ = _ := by simp

/-- Truncated oscillatory phase with the boosted boundary window. -/
def phase (m j s : ℕ) (ω S : ℝ) : ℂ[X] :=
  (window m j S).map Complex.ofRealHom * phaseTaylor s ω

theorem phase_degree (m j s : ℕ) (ω S : ℝ) :
    (phase m j s ω S).natDegree ≤ (2*j+1)*(2*m)+s :=
  natDegree_mul_le.trans (Nat.add_le_add (natDegree_map_le.trans (window_degree m j S)) (taylor_degree s ω))

private theorem phase_eval (m j s : ℕ) (ω S x : ℝ) :
    (phase m j s ω S).eval (x:ℂ) = (((window m j S).eval x:ℝ):ℂ)*(phaseTaylor s ω).eval (x:ℂ) := by
  rw [phase,eval_mul]
  exact congrArg (· * (phaseTaylor s ω).eval (x:ℂ)) (eval_map_apply Complex.ofRealHom _)

/-- The near window need only be accurate where the phase is tested.
The interval `[0,R]` also covers the transition region of the window.
All parameters and the single polynomial precede the displacement. -/
theorem phase_bounds {m j s : ℕ} (hm : 1 ≤ m) {ω S R δ η : ℝ} (hS : 0 < S)
    (hδR : δ ≤ R) (hδS : δ ≤ S) (hnear : (m:ℝ)*sqrt (4*δ/S) ≤ 1/32)
    (hfar : 8 ≤ (m:ℝ)*sqrt (4*R/S)) (hη : η ≤ 1)
    (hlocal : (1/2:ℝ)^s * exp (2*|ω| * R) ≤ η)
    (hglobal : (1/4:ℝ)^j * (s*(1+|ω| * S)^s) ≤ 1) :
    (∀ x ∈ Set.Icc (0:ℝ) S, ‖(phase m j s ω S).eval (x:ℂ)‖ ≤ 2) ∧
      ∀ x ∈ Set.Icc (0:ℝ) δ, ‖(phase m j s ω S).eval (x:ℂ)-Complex.exp (Complex.I*ω*x)‖ ≤
        η+(1/4:ℝ)^j := by
  have hunit (x : ℝ) : ‖Complex.exp (Complex.I*(ω:ℂ)*x)‖ = 1 := by
    rw [mul_assoc,← Complex.ofReal_mul,Complex.norm_exp_I_mul_ofReal]
  have hl (x : ℝ) (hx : 0 ≤ x) (hxR : x ≤ R) :
      ‖(phaseTaylor s ω).eval (x:ℂ)-Complex.exp (Complex.I*ω*x)‖ ≤ η := by
    rw [taylor_eval,norm_sub_rev]
    apply (exp_taylor_error ..).trans
    apply le_trans _ hlocal
    simp only [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx,one_mul]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hxR (abs_nonneg ω)]
  constructor
  · intro x hx
    rw [phase_eval,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (window_range hm j hS hx.1 hx.2).1]
    by_cases h : x ≤ R
    · apply (mul_le_of_le_one_left (norm_nonneg _) (window_range hm j hS hx.1 hx.2).2).trans
      have he := norm_sub_norm_le ((phaseTaylor s ω).eval (x:ℂ)) (Complex.exp (Complex.I*ω*x))
      rw [hunit] at he
      linarith [hl x hx.1 h]
    · apply le_trans _ (hglobal.trans (by norm_num : (1:ℝ) ≤ 2))
      apply mul_le_mul (window_far hm j hS hx.1 hx.2 _) (taylor_global s ω hx.1 hx.2) (norm_nonneg _) (by positivity)
      apply hfar.trans
      gcongr; linarith
  · intro x hx
    let w := (window m j S).eval x
    let T := (phaseTaylor s ω).eval (x:ℂ)
    let E := Complex.exp (Complex.I*(ω:ℂ)*x)
    obtain ⟨hw0,hw1⟩ := window_range hm j hS hx.1 (hx.2.trans hδS)
    have hw := window_near hm j hS hx.1 (hx.2.trans hδS) (by
      apply le_trans _ hnear
      gcongr; exact hx.2)
    rw [phase_eval]
    change ‖(w:ℂ)*T-E‖ ≤ _
    rw [show (w:ℂ)*T-E = (w:ℂ)*(T-E)+((w-1:ℝ):ℂ)*E by push_cast; ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hw0,abs_of_nonpos (sub_nonpos.mpr hw1),hunit,mul_one]
    linarith only [hw,(mul_le_of_le_one_left (norm_nonneg (T-E)) hw1).trans (hl x hx.1 (hx.2.trans hδR))]

end PredictiveMemory.BPhysical.PhaseWindow
