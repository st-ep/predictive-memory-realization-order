import PredictiveMemory.CubicScore
import Mathlib.MeasureTheory.Integral.Pi

/-! Integrating an ordered list of label factors over independent time windows.
A label may depend on all earlier label variables, irrespective of their time order. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace PredictiveMemory.CubicExperiment

private def appendTime {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : Fin (n+1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) x t

@[simp] private theorem appendTime_cast {n : ℕ} (x : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    appendTime x t i.castSucc = x i := Fin.snoc_castSucc ..
@[simp] private theorem appendTime_last {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    appendTime x t (Fin.last n) = t := Fin.snoc_last ..

private theorem measurable_appendTime {n : ℕ} :
    Measurable (fun p : ℝ × (Fin n → ℝ) => appendTime p.2 p.1) := by
  apply measurable_pi_iff.mpr
  intro i
  cases i using Fin.lastCases with
  | last => simpa only [appendTime_last] using (measurable_fst : Measurable (Prod.fst : ℝ × (Fin n → ℝ) → ℝ))
  | cast i => simp only [appendTime_cast]; exact (measurable_pi_apply i).comp measurable_snd

/-- Uniform one-variable masses multiply when each of the earlier factors is
independent of the later labels. Each factor may depend on its entire past. -/
theorem label_product_integral_le {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (g : Fin n → (Fin n → ℝ) → ℝ) (bound : Fin n → ℝ)
    (meas : ∀ i, Measurable (g i)) (range : ∀ i x, g i x ∈ Icc (0:ℝ) 1)
    (causal : ∀ i x y, (∀ j ≤ i, x j = y j) → g i x = g i y)
    (mass : ∀ i x, (∫ t, g i (Function.update x i t) ∂μ i) ≤ bound i)
    (nonneg : ∀ i, 0 ≤ bound i) :
    (∫ x, ∏ i, g i x ∂Measure.pi μ) ≤ ∏ i, bound i := by
  classical
  induction n with
  | zero => simp [measureReal_def]
  | succ n ih =>
    let j := Fin.last n
    let ν := fun i : Fin n => μ i.castSucc
    let f := fun (i : Fin n) (x : Fin n → ℝ) => g i.castSucc (appendTime x 0)
    have keep (i : Fin n) (x : Fin n → ℝ) (t : ℝ) :
        g i.castSucc (appendTime x t) = f i x := by
      apply causal
      intro a h
      cases a using Fin.lastCases with
      | last => exact False.elim (not_lt_of_ge h i.castSucc_lt_last)
      | cast z => simp
    have mf : ∀ i, Measurable (f i) := fun i =>
      (meas i.castSucc).comp (measurable_appendTime.comp (measurable_const.prodMk measurable_id))
    have rf : ∀ i x, f i x ∈ Icc (0:ℝ) 1 := fun i x => range i.castSucc _
    have pf : ∀ (i : Fin n) x y, (∀ j ≤ i, x j = y j) → f i x = f i y := by
      intro i x y h
      apply causal
      intro a ha
      cases a using Fin.lastCases with
      | last => exact False.elim (not_lt_of_ge ha i.castSucc_lt_last)
      | cast z => simpa using h z (by exact_mod_cast ha)
    have cf (i : Fin n) (x : Fin n → ℝ) :
        (∫ t, f i (Function.update x i t) ∂ν i) ≤ bound i.castSucc := by
      simpa only [f,ν,appendTime,Fin.snoc_update] using mass i.castSucc (appendTime x 0)
    have inner (x : Fin n → ℝ) :
        (∫ t, g j (appendTime x t) ∂μ j) ≤ bound j := by
      simpa only [j,appendTime,Fin.update_snoc_last] using mass j (appendTime x 0)
    let F := fun x : Fin n → ℝ => ∏ i, f i x
    have nonF (x) : 0 ≤ F x := Finset.prod_nonneg (fun i _ => (rf i x).1)
    have intF : Integrable F (Measure.pi ν) := by
      apply Integrable.of_bound (f := F) ((Finset.measurable_prod _ (fun i _ => mf i)).aestronglyMeasurable) 1
      filter_upwards [] with x
      rw [Real.norm_eq_abs,abs_of_nonneg (nonF x)]
      exact Finset.prod_le_one (fun i _ => (rf i x).1) (fun i _ => (rf i x).2)
    let G := fun p : ℝ × (Fin n → ℝ) => F p.2 * g j (appendTime p.2 p.1)
    have hG : Integrable G ((μ j).prod (Measure.pi ν)) := by
      have mm : Measurable F := Finset.measurable_prod _ (fun i _ => mf i)
      apply Integrable.of_bound (f := G) (((mm.comp measurable_snd).mul ((meas j).comp measurable_appendTime)).aestronglyMeasurable) 1
      filter_upwards [] with p
      dsimp only [G]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (nonF _) (range j _).1)]
      exact mul_le_one₀ (Finset.prod_le_one (fun i _ => (rf i _).1) (fun i _ => (rf i _).2))
        (range j _).1 (range j _).2
    calc
      _ = ∫ p, G p ∂((μ j).prod (Measure.pi ν)) := by
        rw [← ((measurePreserving_piFinSuccAbove μ j).symm).integral_comp']
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,
          j, Fin.insertNth_last', Fin.succAbove_last, Fin.prod_univ_castSucc]
        change (∫ p : ℝ × (Fin n → ℝ), (∏ i : Fin n, g i.castSucc (appendTime p.2 p.1)) * g j (appendTime p.2 p.1) ∂((μ j).prod (Measure.pi ν))) = _
        simp only [keep, G, F, j]
      _ = ∫ x, F x * (∫ t, g j (appendTime x t) ∂μ j) ∂Measure.pi ν := by
        rw [integral_prod_symm G hG]
        simp only [G,integral_const_mul]
      _ ≤ ∫ x, F x * bound j ∂Measure.pi ν := by
        refine integral_mono ?_ (intF.mul_const _) ?_
        · simpa only [G,integral_const_mul] using hG.integral_prod_right
        · intro x; exact mul_le_mul_of_nonneg_left (inner x) (nonF x)
      _ ≤ _ := by
        rw [integral_mul_const,Fin.prod_univ_castSucc]
        exact mul_le_mul_of_nonneg_right (ih ν f _ mf rf pf cf (fun i => nonneg i.castSucc)) (nonneg j)

end PredictiveMemory.CubicExperiment
