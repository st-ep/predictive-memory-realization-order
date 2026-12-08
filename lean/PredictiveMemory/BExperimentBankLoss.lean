import PredictiveMemory.BExperimentBankControls
import PredictiveMemory.BExperimentBankTotal

/-! Choose the gap between neighbouring passes before the number of banks.
At any fixed number of banks the cross-bank leakage and the spatial tails
use at most half of the matched gain at every sufficiently large scale. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped NNReal BigOperators Topology
namespace PredictiveMemory.CubicExperiment.Packing
open ScoreDesign Calendar Calendar.Schedule

def diagonalUnit (k : ℕ) := (3/200:ℝ)*unitWeight k
def leakUnit (k : ℕ) (c : ℝ) := (1281:ℝ)^4*(4000*stripUnit k c)^2

theorem diagonalUnit_pos (k : ℕ) : 0 < diagonalUnit k := mul_pos (by norm_num) (unitWeight_pos _)
theorem leakUnit_nonneg (k : ℕ) (c : ℝ) : 0 ≤ leakUnit k c := by unfold leakUnit; positivity

theorem exists_period (k : ℕ) (c : ℝ) : ∃ P : ℝ≥0, 8 ≤ (P:ℝ) ∧
    2*leakUnit k c*(64/(P:ℝ)^4) ≤ diagonalUnit k / 8 := by
  have d := diagonalUnit_pos k
  let M := 1024*leakUnit k c/diagonalUnit k
  let P : ℝ≥0 := ⟨max 8 M,le_trans (by norm_num : (0:ℝ) ≤ 8) (le_max_left ..)⟩
  have hP : 8 ≤ (P:ℝ) := le_max_left .. 
  refine ⟨P,hP,?_⟩
  have hM : M ≤ (P:ℝ) := le_max_right .. 
  have hpow : (P:ℝ) ≤ (P:ℝ)^4 := le_self_pow₀ (by linarith) (by norm_num)
  have hm := (div_le_iff₀ d).mp (hM.trans hpow)
  rw [mul_div_assoc',div_le_iff₀ (by positivity [show 0 < (P:ℝ) by linarith])]
  linarith

def tailPower {a : ℝ} (s : Scales a) := 2*widthCost s + (2*(2*s.k+1):ℕ) + 1

theorem tail_loss_eventually {a : ℝ} (s : Scales a) (R : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (t : ℝ≥0), (t:ℝ) ≤ 4*R*delayCenter N →
      2*((t:ℝ)^(2*s.k+1))^2*rawTail s.k ((N:ℝ)^(-tailPower s)) ≤
        diagonalUnit s.k/8*((N:ℝ)^(-widthCost s))^2 := by
  let m := 2*(2*s.k+1)
  let C := 2*(4*(R:ℝ)*delayUnit)^m*(100*((2:ℝ)^(2*s.k+1))^2)
  have dvd := diagonalUnit_pos s.k
  have nn := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (8*C/diagonalUnit s.k)
  filter_upwards [nn,eventually_ge_atTop 1] with N hN n₁ t ht
  have pos : 0 < (N:ℝ) := by exact_mod_cast n₁
  have tmax : (t:ℝ) ≤ (4*R*delayUnit)*N := by
    rw [delayCenter_eq] at ht; dsimp [delayUnit]; linarith only [ht]
  have target : 8*C ≤ diagonalUnit s.k*N := by linarith only [(div_le_iff₀ dvd).mp hN]
  have ex : (N:ℝ)^m * (N:ℝ)^(-tailPower s)=((N:ℝ)^(-widthCost s))^2/(N:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_add pos,← Real.rpow_mul_natCast pos.le,div_eq_mul_inv,
      ← Real.rpow_neg_one,← Real.rpow_add pos]
    congr 1; dsimp [tailPower,m]; push_cast; ring
  have upper := pow_le_pow_left₀ (show 0 ≤ (t:ℝ) from t.2) tmax m
  have tpow : ((t:ℝ)^(2*s.k+1))^2=(t:ℝ)^m := by rw [← pow_mul]; congr 1; dsimp [m]; omega
  rw [tpow]
  unfold rawTail
  calc
    _ ≤ 2*((4*R*delayUnit)*(N:ℝ))^m*(100*((2:ℝ)^(2*s.k+1))^2*(N:ℝ)^(-tailPower s)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left upper (by norm_num)) (by positivity)
    _ = C*((N:ℝ)^m*(N:ℝ)^(-tailPower s)) := by rw [mul_pow]; dsimp [C]; ring
    _ = (C/(N:ℝ))*((N:ℝ)^(-widthCost s))^2 := by rw [ex]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).mpr (by linarith only [target])) (sq_nonneg _)

theorem cross_loss_eventually (k R : ℕ) (c : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ J : ℕ, (J:ℝ) ≤ delayCenter N →
      2*leakUnit k c*((R*J:ℕ):ℝ)/(delayCenter N)^4 ≤ diagonalUnit k/8 := by
  have dvd := diagonalUnit_pos k
  have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop delayUnit_pos
  filter_upwards [h.eventually_ge_atTop (16*leakUnit k c*R/diagonalUnit k), h.eventually_ge_atTop 1] with N bound H J hJ
  rw [← show delayCenter N=delayUnit*N by exact delayCenter_eq N] at bound H
  let z := delayCenter N
  have h0 : 0 < z := zero_lt_one.trans_le H
  have h1 : 16*leakUnit k c*R ≤ z*diagonalUnit k := (div_le_iff₀ dvd).mp bound
  have h2 : z^2 ≤ z^4 := pow_le_pow_right₀ H (by norm_num)
  have p := mul_le_mul_of_nonneg_right h1 h0.le
  have p' := mul_le_mul_of_nonneg_left hJ (mul_nonneg (leakUnit_nonneg k c) (Nat.cast_nonneg R))
  push_cast
  apply (div_le_iff₀ (pow_pos h0 4)).mpr
  nlinarith only [p,p',mul_le_mul_of_nonneg_right h2 dvd.le]

theorem total_loss (k S J R : ℕ) (P H U c E : ℝ) (near :
    2*leakUnit k c*(64/P^4) ≤ diagonalUnit k/8)
    (cross : 2*leakUnit k c*((R*J:ℕ):ℝ)/H^4 ≤ diagonalUnit k/8)
    (tail : 2*E ≤ diagonalUnit k/8*U^2) (hRJ : 1 ≤ ((R*J:ℕ):ℝ)) :
    2*S*(offCost R J P H (stripUnit k c*U)+E) ≤ diagonalUnit k/2*R*(J*S)*U^2 := by
  let X := ((R*J:ℕ):ℝ)
  have x0 : 0 ≤ X := by dsimp [X]; positivity
  have di := diagonalUnit_pos k
  have near' := mul_le_mul_of_nonneg_right near (mul_nonneg x0 (sq_nonneg U))
  have cross' := mul_le_mul_of_nonneg_right cross (mul_nonneg x0 (sq_nonneg U))
  have tail' := tail.trans (mul_le_mul_of_nonneg_right hRJ (show 0 ≤ diagonalUnit k/8*U^2 by positivity) |>.trans_eq' (by ring))
  have inside : 2*(offCost R J P H (stripUnit k c*U)+E) ≤ diagonalUnit k/2*X*U^2 := by
    change 2*(((1281:ℝ)^4*(4000*(stripUnit k c*U))^2)*(X*(64/P^4)+X^2/H^4)+E) ≤ _
    change 2*leakUnit k c*X/H^4*(X*U^2) ≤ _ at cross'
    unfold leakUnit at near' cross'
    change _ ≤ X*(diagonalUnit k/8*U^2) at tail'
    have three := add_le_add (add_le_add near' cross') tail'
    apply le_trans _ (three.trans _)
    · exact le_of_eq (by ring)
    · nlinarith only [mul_nonneg di.le (mul_nonneg x0 (sq_nonneg U))]
  have final := mul_le_mul_of_nonneg_left inside (Nat.cast_nonneg S)
  dsimp only [X] at final
  push_cast at final ⊢
  linarith only [final]

end PredictiveMemory.CubicExperiment.Packing
