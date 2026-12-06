import PredictiveMemory.LowerFamily
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A single forward program detects the normalized segment whenever a common
weighted family of programs approximates each Walsh observable uniformly. -/

noncomputable section
open Set MeasureTheory
namespace PredictiveMemory.LowerPulse
open LowerFamily

theorem l1_le_sqrt_count {τ : Type*} [Fintype τ] (a : τ → ℝ) (ha : ∑ i, (a i)^2 = 1) :
    ∑ i, |a i| ≤ Real.sqrt (Fintype.card τ) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |a i|) (fun _ : τ => (1:ℝ))
  simp only [mul_one,sq_abs,ha,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,one_mul,mul_one] at h
  exact (Real.le_sqrt (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).2 h

/-- The bounds use the number of signs in the population. No regularity of the
distribution of initial points along the individual segments is needed beyond integrability. -/
theorem one_forward_probe_for_character {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    (a : Sign ι → ℝ) (ha : ∑ ξ, (a ξ)^2 = 1)
    (probe : J → Sign ι → ℝ → ℝ)
    (hint : ∀ j ξ, IntervalIntegrable (probe j ξ) volume 0 1)
    {e B κ : ℝ} (he : 0 ≤ e) (hκ : 0 ≤ κ)
    (hgain : e * Real.sqrt (Fintype.card (Sign ι)) + B*κ < 1)
    (S : Finset ι) (hS : 1 ≤ |walsh a S|) (c : J → ℝ) (hbudget : (∑ j, |c j|) ≤ B)
    (hfit : ∀ ξ θ, θ ∈ Icc (0:ℝ) 1 → |character S ξ - ∑ j, c j * probe j ξ θ| ≤ e) :
    ∃ j, κ ≤ |∑ ξ, a ξ * ∫ θ in (0:ℝ)..1, probe j ξ θ| := by
  classical
  let b := fun (j : J) ξ => ∫ θ in (0:ℝ)..1, probe j ξ θ
  have hdiff (ξ : Sign ι) : |character S ξ - ∑ j, c j * b j ξ| ≤ e := by
    let f := fun θ => character S ξ - ∑ j, c j * probe j ξ θ
    have hsum : IntervalIntegrable (fun θ => ∑ j, c j * probe j ξ θ) volume 0 1 := by
      have hg := IntervalIntegrable.sum Finset.univ (fun j _ => (hint j ξ).const_mul (c j))
      convert hg using 1
      funext θ
      simp only [Finset.sum_apply]
    have hi : IntervalIntegrable f volume 0 1 :=
      (intervalIntegrable_const (c:=character S ξ)).sub hsum
    have heq : ∫ θ in (0:ℝ)..1, f θ = character S ξ - ∑ j, c j * b j ξ := by
      dsimp [f]
      rw [intervalIntegral.integral_sub (intervalIntegrable_const (c:=character S ξ)) hsum,
        intervalIntegral.integral_finset_sum (fun j _ => (hint j ξ).const_mul (c j))]
      simp [b,intervalIntegral.integral_const_mul]
    rw [← heq]
    apply (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    have h := intervalIntegral.integral_mono_on zero_le_one hi.abs
      (intervalIntegrable_const (μ:=volume) (c:=e)) (fun θ hθ => hfit ξ θ hθ)
    simpa using h
  let w := fun ξ => ∑ j, c j * b j ξ
  have h1 : |∑ ξ, a ξ * (character S ξ - w ξ)| ≤ e * Real.sqrt (Fintype.card (Sign ι)) := calc
    _ ≤ ∑ ξ, |a ξ| * |character S ξ - w ξ| := by simpa only [abs_mul] using
      (Finset.abs_sum_le_sum_abs (fun ξ => a ξ * (character S ξ - w ξ)) Finset.univ)
    _ ≤ ∑ ξ, |a ξ| * e := Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left (hdiff ξ) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul,mul_comm e]; exact mul_le_mul_of_nonneg_right (l1_le_sqrt_count a ha) he
  by_contra! hbad
  have h2 : |∑ ξ, a ξ * w ξ| ≤ B*κ := calc
    _ = |∑ j, c j * ∑ ξ, a ξ * b j ξ| := by
      congr 1
      simp only [w,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ξ _ => by ring
    _ ≤ ∑ j, |c j| * |∑ ξ, a ξ * b j ξ| := by simpa only [abs_mul] using
      (Finset.abs_sum_le_sum_abs (fun j => c j * ∑ ξ, a ξ * b j ξ) Finset.univ)
    _ ≤ ∑ j, |c j| * κ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hbad j).le (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hbudget hκ
  have hold : walsh a S = (∑ ξ, a ξ * (character S ξ - w ξ)) + ∑ ξ, a ξ * w ξ := by
    simp only [walsh,mul_sub,Finset.sum_sub_distrib,sub_add_cancel]
  rw [hold] at hS
  linarith [abs_add_le (∑ ξ, a ξ * (character S ξ - w ξ)) (∑ ξ, a ξ * w ξ)]
theorem one_forward_probe {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    (a : Sign ι → ℝ) (ha : ∑ ξ, (a ξ)^2 = 1)
    (probe : J → Sign ι → ℝ → ℝ)
    (hint : ∀ j ξ, IntervalIntegrable (probe j ξ) volume 0 1)
    {e B κ : ℝ} (he : 0 ≤ e) (hκ : 0 ≤ κ)
    (hgain : e * Real.sqrt (Fintype.card (Sign ι)) + B*κ < 1)
    (happrox : ∀ S : Finset ι, ∃ c : J → ℝ, (∑ j, |c j|) ≤ B ∧
      ∀ ξ θ, θ ∈ Icc (0:ℝ) 1 → |character S ξ - ∑ j, c j * probe j ξ θ| ≤ e) :
    ∃ j, κ ≤ |∑ ξ, a ξ * ∫ θ in (0:ℝ)..1, probe j ξ θ| := by
  obtain ⟨S,hS⟩ := exists_walsh_ge_one a ha
  obtain ⟨c,hbudget,hfit⟩ := happrox S
  exact one_forward_probe_for_character a ha probe hint he hκ hgain S hS c hbudget hfit

end PredictiveMemory.LowerPulse
