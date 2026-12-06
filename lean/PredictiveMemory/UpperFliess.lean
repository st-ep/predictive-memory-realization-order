import PredictiveMemory.UpperChain
import PredictiveMemory.UpperReconstruction
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Finite chronological expansion of a normalized physical plant, with a uniform remainder. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal Topology
namespace PredictiveMemory.Upper

/-- Volterra form of the chronological polynomial. Level zero has no terms.
At every positive level the evaluations are at the original state. -/
def truncated {n m : ℕ} (U : NormalizedUnit n m) (b : Fin n) (u : Input m) (x₀ : State n) :
    ℕ → List (Fin (m+1)) → ℝ → ℝ
  | 0, _, _ => 0
  | k+1, w, t => wordValue U w b x₀ + ∑ j, ∫s in (0:ℝ)..t,
      channel ((inputRep u).val s) j * truncated U b u x₀ k (j::w) s

theorem truncated_continuous {n m : ℕ} (U : NormalizedUnit n m) (b : Fin n)
    (u : Input m) (x₀ : State n) (k : ℕ) (w : List (Fin (m+1))) (T : ℝ) :
    ContinuousOn (truncated U b u x₀ k w) (uIcc 0 T) := by
  induction k generalizing w with
  | zero => exact continuousOn_const
  | succ k ih =>
    apply ContinuousOn.add continuousOn_const
    apply continuousOn_finset_sum
    intro j _
    exact intervalIntegral.continuousOn_primitive_interval'
      (channel_mul_integrable u j ((ih (j::w)).intervalIntegrable)) left_mem_uIcc

/-- A factorial simplex volume for the error, with one factor m+1 per level. -/
theorem simplex_remainder {n m : ℕ} (U : NormalizedUnit n m) (b : Fin n)
    {u : Input m} {x : ℝ → State n} {T : ℝ≥0} (hs : SolvesThrough U.toUnitLaw.field u x T)
    (hc : ∀ t∈Icc (0:ℝ) T, x t∈cube n) (k : ℕ) (w : List (Fin (m+1))) {B : ℝ}
    (bound : ∀ v : List (Fin (m+1)), v.length = k+w.length →
        ∀t∈Icc (0:ℝ) T, |wordValue U v b (x t)| ≤ B) :
    ∀t∈Icc (0:ℝ) T, |wordValue U w b (x t) - truncated U b u (x 0) k w t| ≤
      (m+1:ℝ)^k * B * (t^k / k.factorial) := by
  induction k generalizing w with
  | zero =>
    intro t ht
    simpa [truncated] using bound w (by simp) t ht
  | succ k ih =>
    intro t ht
    have it (s : ℝ) (h : s∈Icc 0 t) : s∈Icc (0:ℝ) T := ⟨h.1,h.2.trans ht.2⟩
    have hs' : SolvesThrough U.toUnitLaw.field u x ⟨t,ht.1⟩ :=
      fun s h => hs _ (it s h)
    have wid := word_integral U w b hs' (fun s h => hc s (it s h))
    let E := fun (j : Fin (m+1)) s => wordValue U (j::w) b (x s) - truncated U b u (x 0) k (j::w) s
    let A := (m+1:ℝ)^k * B / k.factorial
    have hI (j : Fin (m+1)) : IntervalIntegrable
        (fun s => channel ((inputRep u).val s) j * wordValue U (j::w) b (x s)) volume 0 t := by
      obtain ⟨_,hK⟩ := word_lipschitz U (j::w) b
      apply channel_mul_integrable
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.1]
      exact (hK.comp (path_lipschitz U hs' (fun s h => hc s (it s h))) (fun s h => hc s (it s h))).continuousOn
    have hTr (j : Fin (m+1)) := channel_mul_integrable u j
      ((truncated_continuous U b u (x 0) k (j::w) t).intervalIntegrable)
    have eq : wordValue U w b (x t) - truncated U b u (x 0) (k+1) w t =
        ∑ j, ∫s in (0:ℝ)..t, channel ((inputRep u).val s) j * E j s := by
      simp only [NNReal.coe_mk] at wid
      simp only [truncated, wid, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [←intervalIntegral.integral_sub (hI j) (hTr j)]
      apply intervalIntegral.integral_congr
      intro s _
      exact (mul_sub _ _ _).symm
    have each (j : Fin (m+1)) :
        |∫s in (0:ℝ)..t, channel ((inputRep u).val s) j * E j s| ≤ A*t^(k+1)/(k+1) := by
      have hcalc : (∫s in (0:ℝ)..t, A*s^k) = A*t^(k+1)/(k+1) := by
        rw [intervalIntegral.integral_const_mul, integral_pow]
        simp [mul_div_assoc]
      rw [←hcalc]
      rw [←Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_
        ((continuous_const.mul (continuous_id.pow k)).intervalIntegrable 0 t)
      filter_upwards with s h
      have hs0 := it s ⟨h.1.le,h.2⟩
      have ih' := ih (j::w) (fun v hv => bound v (by simp at hv ⊢; omega)) s hs0
      rw [Real.norm_eq_abs,abs_mul]
      calc
        _ ≤ 1*|E j s| := mul_le_mul_of_nonneg_right (channel_bound _ _) (abs_nonneg _)
        _ ≤ _ := by simpa [E,A,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using ih'
    rw [eq]
    calc
      _ ≤ ∑ j, |∫s in (0:ℝ)..t, channel ((inputRep u).val s) j * E j s| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (m+1), A*t^(k+1)/(k+1) := Finset.sum_le_sum fun j _ => each j
      _ = _ := by simp [A,Nat.factorial_succ,pow_succ, div_eq_mul_inv, mul_inv_rev]; ring

/-- Coordinate error for an actual flow block starting anywhere in the cube. -/
theorem short_block_error {n m : ℕ} (U : NormalizedUnit n m) (x₀ : Control n)
    (u : Input m) (T : ℝ≥0) (b : Fin n) (p : ℕ) :
    |U.trajectory x₀.val x₀.property u T b - truncated U b u x₀.val (p+1) [] T|
      ≤ (640*n*(m+1)*Real.exp 1*(T:ℝ))^(p+1) := by
  let x := U.trajectory x₀.val x₀.property u
  have h0 : x 0 = x₀.val := U.initial _ _ _
  have hc (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) : x t ∈ cube n :=
    U.invariant u x ⟨t,ht.1⟩ (h0 ▸ x₀.property) (U.solves _ _ _ _)
  let k := p+1
  let B := 2*(320*n*(k:ℝ))^k
  have hb (v : List (Fin (m+1))) (hv : v.length=k+([] : List (Fin (m+1))).length) (t : ℝ) (ht : t∈Icc (0:ℝ) T) :
      |wordValue U v b (x t)| ≤ B := by
    have hl : v.length=k := by simpa using hv
    apply (Complex.abs_re_le_norm _).trans
    simpa [hl,B] using coordinate_word_bound U v (by rw [hl]; exact Nat.succ_pos _) b ⟨x t,hc t ht⟩
  have est := simplex_remainder U b (U.solves _ _ _ T) hc k [] hb T ⟨T.2,le_rfl⟩
  rw [U.initial] at est
  change |x T b - truncated U b u x₀.val k [] T| ≤ _
  apply est.trans
  have hfac := Real.pow_div_factorial_le_exp (k:ℝ) (Nat.cast_nonneg _) k
  have hfac' : (k:ℝ)^k/k.factorial ≤ (Real.exp 1)^k := by
    simpa only [←Real.exp_nat_mul,mul_one] using hfac
  have htwo : (2:ℝ) ≤ 2^k := by
    dsimp [k]; rw [pow_succ]; linarith [show (1:ℝ) ≤ 2^p from one_le_pow₀ (by norm_num)]
  calc
    _ = 2 * ((320*n*(m+1)*(T:ℝ))^k) * ((k:ℝ)^k/k.factorial) := by simp [B,mul_pow]; ring
    _ ≤ (2:ℝ)^k * ((320*n*(m+1)*(T:ℝ))^k) * (Real.exp 1)^k := by gcongr
    _ = _ := by rw [←mul_pow,←mul_pow]; congr 1; ring

end PredictiveMemory.Upper
