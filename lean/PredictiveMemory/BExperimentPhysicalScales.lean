import PredictiveMemory.CubicBankKernels
import PredictiveMemory.CubicLeafCount
import PredictiveMemory.CubicPhysicalFactors
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! Global masses of the actual delay and smoothing kernels, the number
of packed leaves and the uniform small step for all the normalized wires. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped NNReal BigOperators Topology
namespace PredictiveMemory.CubicExperiment.PhaseGate
open Packing ScoreDesign BPhysical

def delayEnvelope (x : ℝ) := (1281:ℝ)^4/(1+|x|)^4
def delayMass := ∫ x : ℝ, delayEnvelope x

theorem delayEnvelope_int : Integrable delayEnvelope := by
  have h := (integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=4) (by norm_num)).const_mul ((1281:ℝ)^4)
  apply h.congr (ae_of_all ..)
  intro x
  change (1281:ℝ)^4*(1+‖x‖)^(-(4:ℝ))=_
  simp [delayEnvelope,Real.rpow_neg (by positivity : 0 ≤ 1+|x|),Real.norm_eq_abs,div_eq_mul_inv]

theorem delay_mass {N : ℕ} (hn : 0 < N) {t : ℝ} (ht : 0 ≤ t) : (∫ z in (0:ℝ)..t, |delay N z|) ≤ delayMass := by
  let f := fun z : ℝ => delayEnvelope (z-delayCenter N)
  have hf : Integrable f := delayEnvelope_int.comp_sub_right (delayCenter N)
  calc
    _ ≤ ∫ z in (0:ℝ)..t, f z := by
      apply intervalIntegral.integral_mono_on ht ((delay_continuous N).abs.intervalIntegrable ..) (hf.intervalIntegrable ..)
      intro z hz; rw [abs_of_nonneg (delay_mem hn hz.1).1]; exact delay_quartic hn hz.1
    _ ≤ ∫ z, f z := by
      rw [intervalIntegral.integral_of_le ht]
      apply setIntegral_le_integral hf (ae_of_all _ (fun z => by dsimp [f,delayEnvelope]; positivity))
    _ = delayMass := integral_sub_right_eq_self (μ:=volume) delayEnvelope (delayCenter N) 

theorem delayMass_nonneg : 0 ≤ delayMass := integral_nonneg fun x => by dsimp [delayEnvelope]; positivity

theorem smoothing_mass {R N : ℕ} {t : ℝ} (ht : 0 ≤ t) (accuracy : ℝ) (ha : 0 < bankRate R N) (ha' : bankRate R N ≤ 1) :
    (∫ z in (0:ℝ)..t, |smoothing (bankRate R N) (smoothingDegree accuracy R N) z|) ≤ 16*R*delayUnit*N := by
  let a := bankRate R N
  have ne : -a < 0 := neg_lt_zero.mpr ha
  have b := setIntegral_mono_set (s := Ioc (0:ℝ) t) (integrableOn_exp_mul_Ioi ne 0) (ae_of_all _ (fun x => (exp_pos _).le))
    (ae_of_all _ fun x (hx : x ∈ Ioc (0:ℝ) t) => hx.1)
  rw [integral_exp_mul_Ioi ne] at b
  calc
    _ ≤ ∫ z in (0:ℝ)..t, exp (-a*z) := by
      apply intervalIntegral.integral_mono_on ht ((smoothing_continuous ..).abs.intervalIntegrable ..) (by apply Continuous.intervalIntegrable; fun_prop)
      intro z hz
      have h := smoothing_bounds ha' hz.1 (smoothingDegree accuracy R N)
      rw [abs_of_nonneg h.1]; exact h.2
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le ht]
      apply b.trans_eq
      simp [a,bankRate,delayCenter_eq,delayUnit]; ring

def stepCost (k : ℕ) := 2*|spaceCost k|+2
def wireStep (k N : ℕ) := exp (-stepCost k*N)

theorem stepCost_pos (k : ℕ) : 0 < stepCost k := by unfold stepCost; positivity

theorem step_laws (k : ℕ) : ∀ᶠ N : ℕ in atTop, 0 < wireStep k N ∧
    16384*(2*k-1:ℕ)*wireStep k N ≤ 1 ∧ -log (wireStep k N) ≤ stepCost k*N := by
  have h := tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (stepCost_pos k))
  have t := tendsto_exp_atBot.comp h
  have n : Tendsto (fun N : ℕ => 16384*((2*k-1:ℕ):ℝ)*wireStep k N) atTop (nhds 0) := by
    simpa [wireStep,neg_mul] using t.const_mul (16384*((2*k-1:ℕ):ℝ))
  filter_upwards [n.eventually_le_const (by norm_num : (0:ℝ)<1)] with N hn
  exact ⟨exp_pos _,hn,by simp [wireStep]⟩

end PredictiveMemory.CubicExperiment.PhaseGate
