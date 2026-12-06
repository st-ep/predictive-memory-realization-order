import PredictiveMemory.LowerPulseAmplitude
import PredictiveMemory.LowerPulseLifts

/-! Differentiating the actual piecewise Volterra solution in its amplitude and
initial state gives the inhomogeneous variational equation on every slot. -/

noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology NNReal
namespace PredictiveMemory.LowerPulse

def valueAt (n : ℕ) (t : PulseTime) : PathState n →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i => (ContinuousMap.evalCLM ℂ t).comp (ContinuousLinearMap.proj i)

theorem fieldValue_analytic {n : ℕ} (Q : Fin n → MvPolynomial (Fin n) ℝ) (x : Fin n → ℂ) :
    AnalyticAt ℂ (fieldValue Q) x := by
  apply analyticAt_pi_iff.mpr; intro i
  change AnalyticAt ℂ (fun y : Fin n → ℂ => MvPolynomial.eval₂ (algebraMap ℝ ℂ) y (Q i)) x
  simp_rw [MvPolynomial.eval₂_eq']
  apply Finset.analyticAt_fun_sum; intro e _
  apply analyticAt_const.mul; apply Finset.analyticAt_fun_prod; intro j _
  exact ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin n => ℂ) j).analyticAt x).pow _

/-- Evaluation in the time variable commutes with state differentiation of the
polynomial substitution operator on paths. -/
theorem valueAt_pathField_derivative {n : ℕ} (Q : Fin n → MvPolynomial (Fin n) ℝ)
    (x h : PathState n) (t : PulseTime) :
    valueAt n t (fderiv ℂ (pathField Q) x h) =
      fderiv ℂ (fieldValue Q) (pathValue x t) (pathValue h t) := by
  have hl := (valueAt n t).hasFDerivAt.comp x (pathField_analytic Q x).differentiableAt.hasFDerivAt
  have hr := (fieldValue_analytic Q (valueAt n t x)).differentiableAt.hasFDerivAt.comp x (valueAt n t).hasFDerivAt
  have e : (valueAt n t) ∘ pathField Q = fieldValue Q ∘ (valueAt n t) := by
    funext y; ext i; exact pathField_apply Q y i t
  rw [e] at hl
  exact DFunLike.congr_fun (hl.unique hr) h

def linearizedVelocity {n j : ℕ} (A B : Fin j → Fin n → MvPolynomial (Fin n) ℝ)
    (u a : Fin j → ℂ) (y v : SchedulePath n j) : SchedulePath n j := fun i =>
  fderiv ℂ (pathField (A i)) (y i) (v i) + u i • fderiv ℂ (pathField (B i)) (y i) (v i)
    + a i • pathField (B i) (y i)

theorem linearizedVelocity_value {n j : ℕ} (A B : Fin j → Fin n → MvPolynomial (Fin n) ℝ)
    (u a : Fin j → ℂ) (y v : SchedulePath n j) (i : Fin j) (t : PulseTime) :
    valueAt n t (linearizedVelocity A B u a y v i) =
      fderiv ℂ (physicalVelocity A B u i) (pathValue (y i) t) (pathValue (v i) t) +
        a i • fieldValue (B i) (pathValue (y i) t) := by
  have hA := (fieldValue_analytic (A i) (pathValue (y i) t)).differentiableAt.hasFDerivAt
  have hB := (fieldValue_analytic (B i) (pathValue (y i) t)).differentiableAt.hasFDerivAt
  have hD := (hA.add (hB.const_smul (u i))).fderiv
  change valueAt n t (_ + _ + _) = _
  rw [map_add,map_add,map_smul,map_smul,valueAt_pathField_derivative,valueAt_pathField_derivative]
  change _ = fderiv ℂ (fieldValue (A i) + u i • fieldValue (B i)) _ _ + _
  rw [hD]
  congr 1
  congr 1
  ext l
  exact pathField_apply (B i) (y i) l t

private theorem velocity_variation {n j : ℕ} (A B : Fin j → Fin n → MvPolynomial (Fin n) ℝ)
    (u a : Fin j → ℂ) (y v : SchedulePath n j) :
    fderiv ℂ (scheduleVelocity A B) (u,y) (a,v) = linearizedVelocity A B u a y v := by
  ext i : 1
  let P := (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin j => PathState n) i)
  let C := (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin j => ℂ) i)
  have hy := P.hasFDerivAt.comp (u,y) (ContinuousLinearMap.snd ℂ _ _).hasFDerivAt
  have hu := C.hasFDerivAt.comp (u,y) (ContinuousLinearMap.fst ℂ _ _).hasFDerivAt
  have hA := (pathField_analytic (A i) (y i)).differentiableAt.hasFDerivAt.comp (u,y) hy
  have hB := (pathField_analytic (B i) (y i)).differentiableAt.hasFDerivAt.comp (u,y) hy
  have h := hA.add (hu.smul hB)
  have h' := P.hasFDerivAt.comp (u,y) (scheduleVelocity_analytic A B (u,y)).differentiableAt.hasFDerivAt
  have e := DFunLike.congr_fun (h'.unique h) (a,v)
  simpa only [linearizedVelocity,ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,add_assoc] using e

/-- The derivative of a fixed-switch schedule satisfies the inhomogeneous
variational integral equation, for every direction in its parameter space.
Both the initial condition and the amplitudes may depend on the parameter. -/
theorem schedule_first_variation {n j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A B : Fin j → Fin n → MvPolynomial (Fin n) ℝ) (τ : Fin j → ℝ≥0)
    {p : E} (x : E → SchedulePath n j) (u : E → Fin j → ℂ) (Y : E → SchedulePath n j)
    (hx : DifferentiableAt ℂ x p) (hu : DifferentiableAt ℂ u p) (hY : DifferentiableAt ℂ Y p)
    (he : ∀ᶠ b in 𝓝 p, Y b = x b + scheduleIntegral n τ (scheduleVelocity A B (u b,Y b)))
    (h : E) :
    fderiv ℂ Y p h = fderiv ℂ x p h + scheduleIntegral n τ
      (linearizedVelocity A B (u p) (fderiv ℂ u p h) (Y p) (fderiv ℂ Y p h)) := by
  have hz := hu.hasFDerivAt.prodMk hY.hasFDerivAt
  have hV := (scheduleVelocity_analytic A B (u p,Y p)).differentiableAt.hasFDerivAt.comp p hz
  have hD := hx.hasFDerivAt.add ((scheduleIntegral n τ).hasFDerivAt.comp p hV)
  have eqn := DFunLike.congr_fun (hD.congr_of_eventuallyEq he).fderiv h
  change fderiv ℂ Y p h = fderiv ℂ x p h + scheduleIntegral n τ
    (fderiv ℂ (scheduleVelocity A B) (u p,Y p) (fderiv ℂ u p h,fderiv ℂ Y p h)) at eqn
  rw [velocity_variation] at eqn
  exact eqn

/-- For a full schedule the Hessian constant depends on the radius of the
amplitude ball and the state bound. Slot count does not enter the bound. -/
theorem schedule_hessian {n j : ℕ} (Y : (Fin j → ℂ) → SchedulePath n j) {ρ r : ℝ}
    (hρ : 0 < ρ) (hY : AnalyticOnNhd ℂ Y (ball 0 ρ))
    (hb : ∀ b, ‖b‖ < ρ → ‖Y b‖ ≤ r) (i : Fin j) {b : Fin j → ℂ} (hv : ‖b‖ < ρ/2/2) :
    ‖fderiv ℂ (fderiv ℂ (fun a => terminal n (Y a i))) b‖ ≤ 32*r/ρ^2 := by
  let P := (terminal n).comp (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin j => PathState n) i)
  apply amplitude_hessian hρ (fun a ha => P.analyticAt _ |>.comp (hY a ha))
    (fun a ha => (terminal_norm _).trans ((norm_le_pi_norm (Y a) i).trans (hb a (mem_ball_zero_iff.mp ha))))
    (mem_ball_zero_iff.mpr hv)

end PredictiveMemory.LowerPulse
