import PredictiveMemory.LowerPulseVariation
import PredictiveMemory.LowerPulseInverse
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Converting the complex uniform radius to the real Euclidean estimate for
the physical endpoint. The number of amplitude slots does not enter the bound. -/

noncomputable section
open Set Metric Filter
open scoped Topology
namespace PredictiveMemory.LowerPulse

variable {E V U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

def realDerivativeMap (J : E →L[ℝ] U) (K : W →L[ℝ] V) : (U →L[ℂ] W) →L[ℝ] E →L[ℝ] V :=
  LinearMap.mkContinuous
    { toFun := fun D => K.comp ((D.restrictScalars ℝ).comp J)
      map_add' := fun a b => by ext x; simp
      map_smul' := fun c a => by ext x; simp }
    (‖K‖*‖J‖) (fun D => by
      calc
        _ ≤ ‖K‖ * (‖D.restrictScalars ℝ‖*‖J‖) := (ContinuousLinearMap.opNorm_comp_le ..).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le ..) (norm_nonneg _))
        _ = (‖K‖*‖J‖)*‖D‖ := by rw [ContinuousLinearMap.norm_restrictScalars]; ring)

omit [CompleteSpace W] in
theorem realDerivativeMap_norm (J : E →L[ℝ] U) (K : W →L[ℝ] V) :
    ‖realDerivativeMap J K‖ ≤ ‖K‖*‖J‖ := LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Restriction to a real amplitude subspace and a real observation multiplies
the complex Hessian estimate by the output operator norm and the square of the
input operator norm. -/
theorem real_endpoint_hessian (J : E →L[ℝ] U) (K : W →L[ℝ] V) (F : U → W) {r M : ℝ}
    (hr : 0 < r) (ha : AnalyticOnNhd ℂ F (ball 0 r)) (hb : ∀ z ∈ ball (0:U) r, ‖F z‖ ≤ M)
    {x : E} (hx : ‖J x‖ < r/2/2) :
    let H := fun b => K (F (J b))
    DifferentiableAt ℝ H x ∧ DifferentiableAt ℝ (fderiv ℝ H) x ∧
      ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ ‖K‖*(32*M/r^2)*‖J‖^2 := by
  let H := fun b => K (F (J b))
  let D := realDerivativeMap J K
  have hx' : J x ∈ ball (0:U) r := mem_ball_zero_iff.mpr (by linarith)
  have hd {a : E} (h : J a ∈ ball (0:U) r) :
      HasFDerivAt H (D (fderiv ℂ F (J a))) a :=
    K.hasFDerivAt.comp a (((ha _ h).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp a J.hasFDerivAt)
  have he : fderiv ℝ H =ᶠ[𝓝 x] fun b => D (fderiv ℂ F (J b)) := by
    filter_upwards [J.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hx')] with b hb'
    exact (hd hb').fderiv
  have hD := D.hasFDerivAt.comp x (((ha _ hx').fderiv.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x J.hasFDerivAt)
  have H' := hD.congr_of_eventuallyEq he
  refine ⟨(hd hx').differentiableAt,H'.differentiableAt,?_⟩
  change ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ _
  rw [H'.fderiv]
  calc
    _ ≤ ‖D‖*(‖(fderiv ℂ (fderiv ℂ F) (J x)).restrictScalars ℝ‖*‖J‖) :=
      (ContinuousLinearMap.opNorm_comp_le ..).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le ..) (norm_nonneg _))
    _ ≤ (‖K‖*‖J‖)*((32*M/r^2)*‖J‖) := by
      rw [ContinuousLinearMap.norm_restrictScalars]
      exact mul_le_mul (realDerivativeMap_norm J K)
        (mul_le_mul_of_nonneg_right (amplitude_hessian hr ha hb (mem_ball_zero_iff.mpr hx)) (norm_nonneg _))
        (by positivity) (by positivity)
    _ = _ := by ring

def embedAmplitude (j : ℕ) : EuclideanSpace ℝ (Fin j) →L[ℝ] (Fin j → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (EuclideanSpace.proj i)

theorem embedAmplitude_norm (j : ℕ) : ‖embedAmplitude j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro a
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2; intro i
  exact (Complex.norm_real (a i)).le.trans (PiLp.norm_apply_le a i)

def realCoordinate (n : ℕ) : (Fin n → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i))

theorem realCoordinate_norm (n : ℕ) : ‖realCoordinate n‖ ≤ Real.sqrt n := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _); intro z
  rw [PiLp.norm_eq_of_L2,← Real.sqrt_sq (norm_nonneg z),← Real.sqrt_mul (Nat.cast_nonneg n)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _i : Fin n, ‖z‖^2 := by
      apply Finset.sum_le_sum; intro i _
      exact pow_le_pow_left₀ (norm_nonneg _) ((Complex.abs_re_le_norm (z i)).trans (norm_le_pi_norm z i)) 2
    _ = _ := by simp

end PredictiveMemory.LowerPulse
