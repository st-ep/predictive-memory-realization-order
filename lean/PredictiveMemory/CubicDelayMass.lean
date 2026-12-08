import PredictiveMemory.CubicArmMass
import Mathlib.Analysis.PSeries

/-! A translated delay kernel acts uniformly on a measure with bounded
mass in each short window. The estimate is independent of the delay. -/
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace PredictiveMemory.CubicExperiment

def shellWeight (τ : ℝ) (n : ℕ) := 1/(1+n*τ)^4

private theorem shell_summable {τ : ℝ} (hτ : 0 < τ) : Summable (shellWeight τ) := by
  let a := min 1 τ
  have ha : 0 < a := lt_min (by norm_num) hτ
  have hb : Summable (fun n : ℕ => 1 / ((n:ℝ)+1)^4) := by
    simpa [Nat.cast_add] using (summable_nat_add_iff (f := fun n : ℕ => 1/(n:ℝ)^4) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1<4))
  apply Summable.of_nonneg_of_le _ _ (hb.mul_left (1/a^4))
  · intro n; unfold shellWeight; positivity
  · intro n
    have hle : a*((n:ℝ)+1) ≤ 1+n*τ := by
      nlinarith [mul_le_mul_of_nonneg_left (min_le_right 1 τ) (Nat.cast_nonneg (α:=ℝ) n), min_le_left (1:ℝ) τ]
    rw [shellWeight, div_mul_div_comm,one_mul,← mul_pow]
    exact one_div_le_one_div_of_le (pow_pos (mul_pos ha (by positivity)) _) (pow_le_pow_left₀ (by positivity) hle 4)

def delayWindowCost (τ : ℝ) := 2 * ∑' n, shellWeight τ n

/-- On the whole line, every translate of the quartic envelope charges at
most this fixed multiple of the supremum of the individual window masses. -/
theorem delay_window_mass {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (t : X → ℝ) (ht : Measurable t) (F : X → ℝ≥0∞) (τ : ℝ) (hτ : 0 < τ) (z : ℝ)
    (M : ℝ≥0∞) (windows : ∀ b : ℝ, (∫⁻ x in t ⁻¹' Icc (b-τ) b, F x ∂μ) ≤ M) :
    (∫⁻ x, ENNReal.ofReal (1/(1+|t x-z|)^4)*F x ∂μ) ≤ ENNReal.ofReal (delayWindowCost τ)*M := by
  let G := fun x => ENNReal.ofReal (1/(1+|t x-z|)^4)*F x
  let plus := fun n : ℕ => t ⁻¹' Icc (z+n*τ) (z+(n+1)*τ)
  let minus := fun n : ℕ => t ⁻¹' Icc (z-(n+1)*τ) (z-n*τ)
  let shell := fun n => plus n ∪ minus n
  have cover : (⋃ n, shell n) = univ := by
    apply eq_univ_of_forall
    intro x
    let n := ⌊|t x-z|/τ⌋₊
    have ha : (n:ℝ)*τ ≤ |t x-z| := (le_div_iff₀ hτ).mp (Nat.floor_le (by positivity))
    have hb : |t x-z| < ((n:ℝ)+1)*τ := (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one _)
    apply mem_iUnion.mpr
    refine ⟨n,?_⟩
    by_cases hz : z ≤ t x
    · rw [abs_of_nonneg (sub_nonneg.mpr hz)] at ha hb
      exact Or.inl ⟨by linarith,by linarith⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hz))] at ha hb
      exact Or.inr ⟨by linarith,by linarith⟩
  have shellBound (n : ℕ) :
      (∫⁻ x in shell n, G x ∂μ) ≤ ENNReal.ofReal (shellWeight τ n)*(2*M) := by
    have hmem : MeasurableSet (shell n) := (ht measurableSet_Icc).union (ht measurableSet_Icc)
    have hpoint (x) (hx : x ∈ shell n) : (n:ℝ)*τ ≤ |t x-z| := by
      rcases hx with hp|hm
      · linarith [hp.1,le_abs_self (t x-z)]
      · linarith [hm.2,neg_le_abs (t x-z)]
    have hplus : (∫⁻ x in plus n,F x ∂μ) ≤ M := by
      simpa only [plus,show z+((n:ℝ)+1)*τ-τ=z+n*τ by ring] using windows (z+((n:ℝ)+1)*τ)
    have hminus : (∫⁻ x in minus n,F x ∂μ) ≤ M := by
      simpa only [minus,show z-(n:ℝ)*τ-τ=z-((n:ℝ)+1)*τ by ring] using windows (z-(n:ℝ)*τ)
    have htotal := (lintegral_union_le (μ:=μ) F (plus n) (minus n)).trans (add_le_add hplus hminus)
    calc _ ≤ ∫⁻ x in shell n, ENNReal.ofReal (shellWeight τ n)*F x ∂μ := by
           apply lintegral_mono_ae
           filter_upwards [ae_restrict_mem (μ:=μ) hmem] with x hx
           exact mul_le_mul' (ENNReal.ofReal_le_ofReal <| one_div_le_one_div_of_le (by positivity)
             (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (hpoint x hx)) 4)) le_rfl
         _ ≤ _ := by
           rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,two_mul]
           exact mul_le_mul' le_rfl htotal
  calc _ = ∫⁻ x in ⋃ n, shell n, G x ∂μ := by rw [cover,Measure.restrict_univ]
       _ ≤ _ := (lintegral_iUnion_le shell G).trans (ENNReal.tsum_le_tsum shellBound)
       _ = _ := by
         rw [ENNReal.tsum_mul_right,← ENNReal.ofReal_tsum_of_nonneg]
         · rw [delayWindowCost,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
           ring
         · intro n; unfold shellWeight; positivity
         · exact shell_summable hτ

end PredictiveMemory.CubicExperiment
