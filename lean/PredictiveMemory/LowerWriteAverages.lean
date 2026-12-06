import PredictiveMemory.LowerWriteSchedule
import PredictiveMemory.LowerPulseChoice

/-! A positive-length reserved slot preserves the writing probe. This is the
bridge between a test at its starting time and the averaged Jacobian column. -/
noncomputable section
open Set Metric Matrix Filter MeasureTheory
open scoped NNReal Topology
namespace PredictiveMemory.LowerPulse

def slotAverage {M : ℕ} (ell : ℝ≥0) (W : ℝ → State M) : State M :=
  fun i => (ell:ℝ)⁻¹ * ∫s in (0:ℝ)..ell, W s i

theorem average_coord_bound {M : ℕ} {ell : ℝ≥0} (he : 0<ell) (W : ℝ → State M)
    {C : ℝ} (hC : ∀t∈Icc (0:ℝ) ell, ∀i, |W t i| ≤ C) (i : Fin M) :
    |slotAverage ell W i| ≤ C := by
  have hr : 0<(ell:ℝ) := he
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=(ell:ℝ))
    (f:=fun t => W t i) (C:=C) (fun t ht => hC t
      (by simpa [uIcc_of_le ell.coe_nonneg] using uIoc_subset_uIcc ht) i)
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg ell.coe_nonneg] at h
  change |(ell:ℝ)⁻¹ * _| ≤ C
  rw [abs_mul,abs_of_pos (inv_pos.mpr hr),inv_mul_eq_div,div_le_iff₀ hr]
  exact h

theorem average_coord_error {M : ℕ} {ell : ℝ≥0} (he : 0<ell) (W : ℝ → State M)
    (hI : ∀i, IntervalIntegrable (fun t => W t i) volume 0 ell) {L : ℝ}
    (hL : ∀t∈Icc (0:ℝ) ell, ∀i, |W t i-W 0 i| ≤ L*ell) (i : Fin M) :
    |slotAverage ell W i-W 0 i| ≤ L*ell := by
  have h := average_coord_bound he (fun t j => W t j-W 0 j) hL i
  unfold slotAverage at h ⊢
  rw [intervalIntegral.integral_sub (hI i) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_sub] at h
  simpa [←mul_assoc,(show (ell:ℝ) ≠ 0 from ne_of_gt he)] using h

theorem average_row {M : ℕ} {ell : ℝ≥0} (he : 0<ell) (W : ℝ → State M) (a : State M)
    (ha : a ⬝ᵥ a=1) {L C κ : ℝ} (hκ : 0<κ)
    (hI : ∀i, IntervalIntegrable (fun t => W t i) volume 0 ell)
    (hBound : ∀t∈Icc (0:ℝ) ell, ∀i, |W t i| ≤ C)
    (hSpeed : ∀t∈Icc (0:ℝ) ell, ∀i, |W t i-W 0 i| ≤ L*ell)
    (hgain : κ ≤ |a ⬝ᵥ W 0|) (hloss : Real.sqrt M*(L*ell) ≤ κ/2) :
    slotAverage ell W ⬝ᵥ slotAverage ell W ≤ M*C^2 ∧
    4*(κ^2/16) ≤ (a ⬝ᵥ slotAverage ell W)^2 := by
  let w := slotAverage ell W
  constructor
  · change (∑i, w i*w i) ≤ _
    calc
      _ ≤ ∑_i : Fin M, C^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [←sq]
        exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (average_coord_bound he W hBound i) 2)
      _ = _ := by simp
  have hsum : ∑i, a i^2 = 1 := by simpa [dotProduct,pow_two] using ha
  have hL : 0 ≤ L*ell := by
    have hM : Nonempty (Fin M) := by
      by_contra! h
      haveI : IsEmpty (Fin M) := h
      simp at hsum
    obtain ⟨i⟩ := hM
    simpa using hSpeed 0 ⟨le_rfl,ell.2⟩ i
  have hd : |a ⬝ᵥ w-a ⬝ᵥ W 0| ≤ κ/2 := by
    rw [←dotProduct_sub]
    calc
      _ ≤ ∑i, |a i * (w i-W 0 i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑i, |a i| * (L*ell) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (average_coord_error he W hI hSpeed i) (abs_nonneg _)
      _ ≤ _ := by rw [←Finset.sum_mul]; exact (mul_le_mul_of_nonneg_right (l1_le_sqrt_count a hsum) hL).trans (by simpa using hloss)
  have htri := abs_sub_le (a ⬝ᵥ W 0) (a ⬝ᵥ w) 0
  simp only [sub_zero] at htri
  rw [abs_sub_comm (a ⬝ᵥ w)] at hd
  have habs : κ/2 ≤ |a ⬝ᵥ w| := by linarith
  have hs := pow_le_pow_left₀ (by positivity : 0≤κ/2) habs 2
  rw [sq_abs] at hs
  linarith

end PredictiveMemory.LowerPulse
