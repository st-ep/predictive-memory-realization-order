import PredictiveMemory.BPhysicalModeProducts
import PredictiveMemory.BPhysicalTestExpansion

/-! On two spans the Newton monomials distribute exactly into products of
ordered single integrals of elementary waves. A single cutoff controls the
sum of the mode frequencies across all integrals. -/
noncomputable section
open Set Real Finset MeasureTheory
namespace PredictiveMemory.BPhysical.ModeProducts
open MaskSpectrum WeightedSeries

section
variable {J : Type*} [Fintype J] {B : ℕ} {slots : J → ℕ}

def waveProduct (g : (j : J) → Fin (slots j) → Mode → ℝ → ℝ)
    (l r : J → ℝ) (x : Tuple B J slots) : ℝ :=
  ∏ j, ∫ t in l j..r j, ∏ i, g j i (x j i).val t

private def finiteMask (w : (j : J) → Fin (slots j) → Mode → ℝ)
    (g : (j : J) → Fin (slots j) → Mode → ℝ → ℝ)
    (j : J) (i : Fin (slots j)) (t : ℝ) := ∑ m : Limited B, w j i m.val*g j i m.val t

private theorem distribute (w : (j : J) → Fin (slots j) → Mode → ℝ)
    (g : (j : J) → Fin (slots j) → Mode → ℝ → ℝ)
    (hg : ∀ j i m, Continuous (g j i m)) (l r : J → ℝ) :
    (∏ j, ∫ t in l j..r j, ∏ i, finiteMask (B:=B) w g j i t) =
      ∑ x : Tuple B J slots, coefficient w x*waveProduct g l r x := by
  classical
  let H (j) (x : Fin (slots j) → Limited B) (t : ℝ) := ∏ i, g j i (x i).val t
  let a (j) (x : Fin (slots j) → Limited B) := ∏ i, w j i (x i).val
  have h (j) (t : ℝ) :
      (∏ i, finiteMask (B:=B) w g j i t) = ∑ x, a j x*H j x t := by
    unfold finiteMask a H
    rw [Fintype.prod_sum]
    simp_rw [Finset.prod_mul_distrib]
  have eq (j) : (∫ t in l j..r j, ∏ i, finiteMask (B:=B) w g j i t) =
      ∑ x, a j x * ∫ t in l j..r j, H j x t := by
    simp_rw [h]
    rw [intervalIntegral.integral_finset_sum]
    · simp_rw [intervalIntegral.integral_const_mul]
    · intro x _
      apply Continuous.intervalIntegrable
      exact continuous_const.mul (continuous_finset_prod _ fun i _ => hg j i (x i).val)
  simp_rw [eq]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  exact prod_mul_distrib

private theorem integral_bound {f : ℝ → ℝ} {H a b : ℝ} (hab : a ≤ b) (hf : ∀ t ∈ Set.Icc a b, |f t| ≤ H) :
    |∫ t in a..b,f t| ≤ H*(b-a) := by
  rw [←Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=H) _).trans_eq
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  intro t ht; rw [uIoc_of_le hab] at ht; exact hf t ⟨ht.1.le,ht.2⟩

/-- The true functions and the cutoff are chosen independently of the
integration intervals. The bound charges every mask once and the final
global frequency cutoff once. In particular, its exponent in M is the
sum of all arities, including one marker per integral. -/
theorem truncate_monomial (w : (j : J) → Fin (slots j) → Mode → ℝ)
    (g : (j : J) → Fin (slots j) → Mode → ℝ → ℝ) (f : (j : J) → Fin (slots j) → ℝ → ℝ)
    (l r : J → ℝ) {M D c β : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D) (hc : 0 ≤ c) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hw : ∀ j i, (∑ m : Limited B, |w j i m.val| * weight c β (frequency m.val)) ≤ M)
    (hw' : ∀ j i, (∑ m : Limited B, |w j i m.val|) ≤ M)
    (hr : ∀ j, l j ≤ r j) (hd : ∀ j, r j-l j ≤ D)
    (hs : ∀ j i, Continuous (f j i)) (hg : ∀ j i m, Continuous (g j i m))
    (hreal : ∀ j i m t, |g j i m t| ≤ 1)
    (hf : ∀ j i t, t ∈ Set.Icc (l j) (r j) → |f j i t| ≤ M)
    (he : ∀ j i t, t ∈ Set.Icc (l j) (r j) →
      |f j i t-∑ m : Limited B, w j i m.val*g j i m.val t| ≤ exp (-c*(B:ℝ)^β)*M) :
    |(∏ j, ∫ t in l j..r j, ∏ i, f j i t) -
      ∑ x : Tuple B J slots with frequencySum x ≤ B, coefficient w x*waveProduct g l r x| ≤
      ((∑ j, slots j : ℕ)+1:ℝ)*exp (-c*(B:ℝ)^β)*D^(Fintype.card J)*M^(∑ j, slots j) := by
  classical
  let z := exp (-c*(B:ℝ)^β)
  have hz : 0 ≤ z := (exp_pos _).le
  let F := finiteMask (B:=B) w g
  have hF (j) (i : Fin (slots j)) (t : ℝ) : |F j i t| ≤ M := by
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (g:=fun m : Limited B => |w j i m.val|) _).trans (hw' j i)
    intro m _; rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hreal ..)
  have contF (j) (i : Fin (slots j)) : Continuous (F j i) :=
    continuous_finset_sum _ fun m _ => continuous_const.mul (hg j i m.val)
  let I (j : J) := ∫ t in l j..r j, ∏ i, f j i t
  let P (j : J) := ∫ t in l j..r j, ∏ i, F j i t
  let C (j : J) := D*M^(slots j)
  have hC (j : J) : 0 ≤ C j := mul_nonneg hD (pow_nonneg hM _)
  have boundProd (j : J) (b : Fin (slots j) → ℝ) (hb : ∀ i, |b i| ≤ M) : |∏ i,b i| ≤ M^(slots j) := by
    rw [Finset.abs_prod]
    simpa using prod_le_prod (s:=univ) (g:=fun _ => M) (fun i _ => abs_nonneg (b i)) (fun i _ => hb i)
  have hI (j : J) : |I j| ≤ C j :=
    (integral_bound (hr j) fun t ht => boundProd j _ fun i => hf j i t ht).trans
      (by dsimp [C]; rw [mul_comm D]; exact mul_le_mul_of_nonneg_left (hd j) (pow_nonneg hM _))
  have hP (j : J) : |P j| ≤ C j :=
    (integral_bound (hr j) fun t _ => boundProd j _ fun i => hF j i t).trans
      (by dsimp [C]; rw [mul_comm D]; exact mul_le_mul_of_nonneg_left (hd j) (pow_nonneg hM _))
  have hIP (j : J) : |I j-P j| ≤ ((slots j:ℝ)*z)*C j := by
    unfold I P
    rw [←intervalIntegral.integral_sub ((continuous_finset_prod _ fun i _ => hs j i).intervalIntegrable ..)
      ((continuous_finset_prod _ fun i _ => contF j i).intervalIntegrable ..)]
    apply (integral_bound (H:=(slots j:ℝ)*z*M^(slots j)) (hr j) ?_).trans
    · calc
        _ ≤ ((slots j:ℝ)*z*M^(slots j))*D := mul_le_mul_of_nonneg_left (hd j) (by positivity)
        _ = _ := by dsimp [C]; ring
    intro t ht
    simpa using prod_error univ (fun i => f j i t) (fun i => F j i t) (fun _ => M) (fun _ => z)
      (fun _ => hM) (fun _ => hz) (fun i => hf j i t ht) (fun i => hF j i t) (fun i => he j i t ht)
  have err₁ := prod_error univ I P C (fun j => (slots j:ℝ)*z) hC (fun _ => mul_nonneg (Nat.cast_nonneg _) hz) hI hP hIP
  have zsum : (∑ j, (slots j:ℝ)*z) = ((∑ j, slots j : ℕ):ℝ)*z := by push_cast; rw [sum_mul]
  rw [zsum] at err₁
  simp only [C,prod_mul_distrib,prod_const,card_univ,prod_pow_eq_pow_sum] at err₁
  have prob (x : Tuple B J slots) : |waveProduct g l r x| ≤ D^Fintype.card J := by
    unfold waveProduct; rw [Finset.abs_prod]
    suffices ∀ j, |∫ t in l j..r j, ∏ i, g j i (x j i).val t| ≤ D from
      (prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => this j)).trans_eq (by simp)
    intro j
    apply (integral_bound (H:=1) (hr j) (fun t _ => ?_)).trans (by simpa using hd j)
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => hreal ..)
  have tail := joint_tail w hc hβ hβ' (pow_nonneg hD _) hw (waveProduct g l r) prob
  change |(∏ j,I j)-_| ≤ _
  apply (abs_sub_le _ (∏ j,P j) _).trans
  have ep : (∏ j,P j) = _ := distribute (B:=B) w g hg l r
  rw [ep]; rw [ep] at err₁
  dsimp only [z] at err₁
  linarith only [err₁,tail]

end
end PredictiveMemory.BPhysical.ModeProducts
