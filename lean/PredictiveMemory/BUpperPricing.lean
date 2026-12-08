import PredictiveMemory.BUpperPulseObservation
import PredictiveMemory.BUpperRegisterLayout
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Population-independent choices for the uniform window estimates. The
integer B is selected from the accuracy and fixed degree before any plant. -/
noncomputable section
open Real Filter Finset
namespace PredictiveMemory.Cubic

structure WindowPrices (n q B : ℕ) (A Cdegree C L : ℝ) : Prop where
  one_le : 1 ≤ L
  block_pos : 0 < B
  step_pos : 0 < 8*L/(B:ℝ)^2
  step_small : 8*L/(B:ℝ)^2 ≤ 1
  short : 40*(8*L/(B:ℝ)^2) ≤ pulseRange n/8
  weight : 1 ≤ (A*L^2)^q
  mass : 2*(B:ℝ)^2*(3*(8*L/(B:ℝ)^2))^q*(A*L^2)^q ≤ 1/1000000
  restart : 160*sqrt n*exp (-(8*L)/4) ≤ (exp (-L)/64)/8
  count : ∀ D : ℕ, (D:ℝ) ≤ Cdegree*L → ((registerCount q B D+1:ℕ):ℝ) ≤ C*(B:ℝ)^2

private theorem cell_mass_identity (q : ℕ) (hq : 1 ≤ q) {B L A : ℝ} (bp : 0 < B) :
    2*B^2*(3*(8*L/B^2))^q*(A*L^2)^q =
      2*(24*A)^q*L^(3*q)/B^(2*(q-1)) := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  rw [Nat.succ_sub_one,show 3*(8*L/B^2)=24*L/B^2 by ring]
  rw [div_pow,mul_pow,mul_pow,mul_pow,pow_mul,pow_mul]
  rw [show (B^2)^(p+1)=(B^2)^p*B^2 by ring]
  have hB : B^2 ≠ 0 := by positivity
  field_simp [hB,bp.ne']; ring

theorem feedback_prices (n q : ℕ) (hq : 2 ≤ q) (A : ℝ) (hA : 1 ≤ A) (Cdegree Cthreshold : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ Cthreshold ≤ C ∧ ∀ L : ℝ, C ≤ L → ∀ B : ℕ, L ≤ B →
      C*L^(3*q) ≤ (B:ℝ)^(2*(q-1)) → WindowPrices n q B A Cdegree C L := by
  let m := 2*(24*A)^q
  let reg := 1+6*(4:ℝ)^q+(6*(4:ℝ)^q+12)*|Cdegree|
  let C := max (max (max (max 8 Cthreshold) (2560/pulseRange n)) (1000000*m))
    (max reg (81920*sqrt n))
  have c8 : 8 ≤ C := (le_max_left ..).trans ((le_max_left ..).trans ((le_max_left ..).trans (le_max_left ..)))
  have ct : Cthreshold ≤ C := (le_max_right ..).trans ((le_max_left ..).trans ((le_max_left ..).trans (le_max_left ..)))
  have cr : 2560/pulseRange n ≤ C := (le_max_right ..).trans ((le_max_left ..).trans (le_max_left ..))
  have cm : 1000000*m ≤ C := (le_max_right ..).trans (le_max_left ..)
  have creg : reg ≤ C := (le_max_left ..).trans (le_max_right ..)
  have cf : 81920*sqrt n ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,by linarith,ct,?_⟩
  intro L hL B hB law
  have l1 : 1 ≤ L := by linarith
  have lp := zero_lt_one.trans_le l1
  have bp := lp.trans_le hB
  have bnat : 0 < B := by exact_mod_cast bp
  have square := mul_le_mul_of_nonneg_left hB bp.le
  have ll := mul_le_mul_of_nonneg_right hB lp.le
  have sq : L*L ≤ (B:ℝ)^2 := by nlinarith only [square,ll]
  have hs : 8*L/(B:ℝ)^2 ≤ 8/L := by
    apply (div_le_div_iff₀ (sq_pos_of_pos bp) lp).mpr
    nlinarith only [sq]
  have pr := pulseRange_pos n
  refine ⟨l1,bnat,by positivity,hs.trans ((div_le_one lp).mpr (c8.trans hL)),?_,?_,?_,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_left hs (by norm_num : 0 ≤ (40:ℝ))).trans
    have xr := (div_le_iff₀ pr).mp (cr.trans hL)
    rw [←mul_div_assoc]; apply (div_le_iff₀ lp).mpr; nlinarith only [xr]
  · exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ l1))
  · rw [cell_mass_identity q (by omega) bp]
    apply (div_le_iff₀ (pow_pos bp _)).mpr
    have e := (mul_le_mul_of_nonneg_right cm (pow_nonneg lp.le (3*q))).trans law
    dsimp only [m] at e; linarith only [e]
  · have bound := (cf.trans hL).trans (show L ≤ exp L by linarith only [Real.add_one_le_exp L])
    have ep := mul_le_mul_of_nonneg_right bound (exp_pos (-L)).le
    rw [←exp_add,add_neg_cancel,exp_zero] at ep
    rw [show -(8*L)/4=(-L)+(-L) by ring,exp_add]
    nlinarith only [mul_le_mul_of_nonneg_right ep (exp_pos (-L)).le]
  · intro D d
    have db := d.trans ((mul_le_mul_of_nonneg_right (le_abs_self Cdegree) lp.le).trans
      (mul_le_mul_of_nonneg_left hB (abs_nonneg _)))
    exact (register_count_bound q B D bnat db).trans (mul_le_mul_of_nonneg_right creg (sq_nonneg _))

end PredictiveMemory.Cubic
