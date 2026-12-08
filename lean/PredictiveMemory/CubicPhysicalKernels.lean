import PredictiveMemory.CubicBankKernels
import PredictiveMemory.CubicPhysicalSpatial
import PredictiveMemory.BPhysicalSpans

noncomputable section
open Real Set Filter
namespace PredictiveMemory.CubicExperiment.Packing
open BPhysical

/-- The four temporal bounds for the five-region comparison all hold for
the actual signed Chebyshev kernel, including the transition at N^γ. -/
theorem span_regimes {γ h A : ℝ} (hg : 0 < γ) (hg' : γ < 1) (hh : h < (1+γ)/2) :
    ∀ᶠ N : ℕ in atTop, ∀ z : ℝ, 0 ≤ z →
      let E := spanKernel N ((N:ℝ)^(γ-1)) z
      |E| ≤ exp (-z) ∧ (RootDetector.passTime ≤ z → |E| ≤ (N:ℝ)^(-A)*exp (-z/2)) ∧
      ((N:ℝ)^γ < z → |E| ≤ exp (-((N:ℝ)^h))*exp (-z/2)) ∧ (z < RootDetector.passTime → 0 ≤ E) := by
  have hτ : 0 < RootDetector.passTime := by norm_num [RootDetector.passTime]
  have hτ' : RootDetector.passTime ≤ 1/2 := by norm_num [RootDetector.passTime]
  have tail := span_tail_eventually hg hg' hτ A
  let d := (1+γ)/2
  have qpos : 0 < d := by dsimp [d]; linarith
  have gr := ((tendsto_rpow_atTop (sub_pos.mpr hh)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 8
  have gg := ((tendsto_rpow_atTop qpos).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (8*log 2)
  filter_upwards [tail,gr,gg,eventually_ge_atTop 2] with N ht sc sl n₂ z hz
  have n1 : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have nn := zero_lt_one.trans_le n1
  have m1 : (N:ℝ)^(γ-1) ≤ 1 := rpow_le_one_of_one_le_of_nonpos n1 (by linarith)
  have mp := rpow_pos_of_pos nn (γ-1)
  have v : (N:ℝ)*(N:ℝ)^(γ-1)=(N:ℝ)^γ := by
    conv_lhs => lhs; rw [← rpow_one (N:ℝ)]
    rw [← rpow_add nn]; congr 1; ring
  have v1 : 1 ≤ (N:ℝ)^γ := one_le_rpow n1 hg.le
  have npos : 0 < N := by omega
  refine ⟨abs_spanKernel_le mp.le hz,fun h => (ht z h).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith only [hz])) (rpow_nonneg nn.le _)),?_,?_⟩
  · intro far
    have raw := span_long npos mp m1 (v.symm ▸ far.le)
    have id : (N:ℝ)*sqrt ((N:ℝ)^(γ-1))=(N:ℝ)^d := by
      rw [sqrt_eq_rpow,← rpow_mul nn.le]
      conv_lhs => lhs; rw [← rpow_one (N:ℝ)]
      rw [← rpow_add nn]; congr 1; dsimp only [d]; ring
    rw [id,← exp_log (by norm_num : (0:ℝ)<2),← exp_add] at raw
    rw [← exp_add]
    apply raw.trans (exp_le_exp.mpr ?_)
    change 8 ≤ (N:ℝ)^(d-h) at sc
    change 8*log 2 ≤ (N:ℝ)^d at sl
    have b := mul_le_mul_of_nonneg_left sc (rpow_nonneg nn.le h)
    rw [← rpow_add nn,add_sub_cancel] at b
    linarith only [b,sl,hz]
  · intro before
    exact (exp_pos _).le.trans (span_short npos mp m1 hz (by rw [v]; linarith only [before,hτ',v1])).1

theorem exponents {a : ℝ} (s : Scales a) :
    ∃ r h : ℝ, s.e < r ∧ r < h ∧ h < s.β₀ ∧ h < s.α ∧ h < (1+s.γ)/2 ∧ 0 < r ∧ h < 1 := by
  let c := min s.β₀ s.α
  have eβ : s.e < s.β₀ := (le_max_left s.e s.dStar).trans_lt ((le_max_left _ _).trans_lt s.tails.1)
  have base : s.e < c := lt_min eβ s.span.2.2.2.1
  let h := (s.e+c)/2
  let r := (s.e+h)/2
  have H : s.e < h ∧ h < c := by dsimp only [h]; constructor <;> linarith
  have R : s.e < r ∧ r < h := by dsimp only [r]; constructor <;> linarith only [H.1]
  have hβ := H.2.trans_le (min_le_left ..)
  have ha := H.2.trans_le (min_le_right ..)
  exact ⟨r,h,R.1,R.2,hβ,ha,ha.trans s.span.2.2.2.2.1,(s.span.1.trans s.span.2.2.1).trans R.1,hβ.trans s.tails.2.1⟩

end PredictiveMemory.CubicExperiment.Packing
