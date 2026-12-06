import PredictiveMemory.LowerPulsePhysical

/-! The physical initial-state derivative in one pulse chart is the genuine
homogeneous variational solution. Triangular first-coordinate modes are recovered
by uniqueness on the whole pulse interval. -/

noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology NNReal
namespace PredictiveMemory.LowerPulse

variable {n : ℕ} {Q : Fin n → MvPolynomial (Fin n) ℝ} {R δ M : ℝ}
  (C : PulseChart Q R δ M)

theorem PulseChart.path_time_derivative {d : ℂ} {x : Fin n → ℂ} (hd : ‖d‖ < δ) (hx : ‖x‖ < R/2)
    {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    HasDerivWithinAt (pathAt (C.path (d,x))) (d • fieldValue Q (pathAt (C.path (d,x)) t)) (Ici t) t := by
  let v := C.path (d,x)
  apply hasDerivWithinAt_pi.mpr; intro i
  have hc : Continuous (fun s => fieldValue Q (pathAt v s) i) :=
    (continuous_apply i).comp ((continuous_iff_continuousAt.mpr (fun w => (fieldValue_analytic Q w).continuousAt)).comp (continuous_pathAt v))
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (a:=0) (b:=t))
    (hc.stronglyMeasurableAtFilter volume _) hc.continuousAt).const_mul d
  apply (h.const_add (x i)).hasDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [Icc_mem_nhdsGE_of_mem ht] with s hs
    simpa [pathAt,pathValue,timeClip,projIcc_of_mem _ hs,v] using C.integral d x hd hx i ⟨s,hs⟩
  · have ht' := Ico_subset_Icc_self ht
    simpa [pathAt,pathValue,timeClip,projIcc_of_mem _ ht',v] using C.integral d x hd hx i ⟨t,ht'⟩

theorem PulseChart.path_start {d : ℂ} {x : Fin n → ℂ} (hd : ‖d‖ < δ) (hx : ‖x‖ < R/2) :
    pathAt (C.path (d,x)) 0 = x := by
  ext i; simpa [pathAt,pathValue,timeClip] using C.integral d x hd hx i ⟨0,by simp⟩

def PulseChart.initialTangent (d : ℂ) (x h : Fin n → ℂ) : PathState n :=
  fderiv ℂ (fun y => C.path (d,y)) x h

theorem PulseChart.initial_integral {d : ℂ} {x : Fin n → ℂ} (hd : ‖d‖ < δ) (hx : ‖x‖ < R/2) (h : Fin n → ℂ) :
    C.initialTangent d x h = constantPath n h + d • integratePath n
      (fderiv ℂ (pathField Q) (C.path (d,x)) (C.initialTangent d x h)) := by
  let Y := fun y => C.path (d,y)
  have hY : DifferentiableAt ℂ Y x := ((C.analytic (d,x) ⟨mem_ball_zero_iff.mpr hd,mem_ball_zero_iff.mpr hx⟩).comp
    (f:= fun y : Fin n → ℂ => (d,y)) (analyticAt_const.prod analyticAt_id)).differentiableAt
  have hE : Y =ᶠ[𝓝 x] fun y => constantPath n y + d • integratePath n (pathField Q (Y y)) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
    ext i t
    simpa [Y,constantPath,integratePath,volterra,primitive,pathField_apply] using C.integral d y hd (mem_ball_zero_iff.mp hy) i t
  have hV := (pathField_analytic Q (Y x)).differentiableAt.hasFDerivAt.comp x hY.hasFDerivAt
  have hI := (integratePath n).hasFDerivAt.comp x hV
  have hD := (constantPath n).hasFDerivAt.add (hI.const_smul d)
  exact DFunLike.congr_fun (hD.congr_of_eventuallyEq hE).fderiv h

theorem PulseChart.initial_time_derivative {d : ℂ} {x : Fin n → ℂ} (hd : ‖d‖ < δ) (hx : ‖x‖ < R/2)
    (h : Fin n → ℂ) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    let V := C.initialTangent d x h
    HasDerivWithinAt (pathAt V)
      (d • fderiv ℂ (fieldValue Q) (pathAt (C.path (d,x)) t) (pathAt V t)) (Ici t) t := by
  let V := C.initialTangent d x h
  let W := fderiv ℂ (pathField Q) (C.path (d,x)) V
  have e := C.initial_integral hd hx h
  apply hasDerivWithinAt_pi.mpr; intro i
  have q : pathValue W (timeClip t) = _ := valueAt_pathField_derivative Q (C.path (d,x)) V (timeClip t)
  have q' : W i (timeClip t) = fderiv ℂ (fieldValue Q) (pathAt (C.path (d,x)) t) (pathAt V t) i := congrFun q i
  have der := ((primitive_derivative (W i) ht).const_mul d).const_add (h i)
  have eqn (s : ℝ) : pathAt V s i = h i + d * primitive (W i) (timeClip s) :=
    congrArg (fun v : PathState n => pathAt v s i) e
  change HasDerivWithinAt (fun s => pathAt V s i) (d * (fderiv ℂ (fieldValue Q) (pathAt (C.path (d,x)) t) (pathAt V t) i)) _ _
  rw [← q']
  exact der.congr (fun s _ => eqn s) (eqn t)

theorem PulseChart.initialTangent_start {d : ℂ} {x : Fin n → ℂ} (hd : ‖d‖ < δ) (hx : ‖x‖ < R/2) (h : Fin n → ℂ) :
    pathAt (C.initialTangent d x h) 0 = h := by
  ext i
  have e := congrArg (fun v : PathState n => v i (timeClip 0)) (C.initial_integral hd hx h)
  simpa [pathAt,pathValue,constantPath,integratePath,volterra,primitive,timeClip] using e

theorem PulseChart.initialTangent_end {d : ℂ} {x : Fin n → ℂ} (hd : ‖d‖ < δ) (hx : ‖x‖ < R/2) (h : Fin n → ℂ) :
    fderiv ℂ (fun y => C.flow (d,y)) x h = terminal n (C.initialTangent d x h) := by
  have hY := ((C.analytic (d,x) ⟨mem_ball_zero_iff.mpr hd,mem_ball_zero_iff.mpr hx⟩).comp
    (f:= fun y : Fin n → ℂ => (d,y)) (analyticAt_const.prod analyticAt_id)).differentiableAt
  exact DFunLike.congr_fun ((terminal n).hasFDerivAt.comp x hY.hasFDerivAt).fderiv h

/-- On a triangular pulse, a scalar solution on an invariant coordinate line
is exactly the physical first derivative on that line. -/
theorem PulseChart.scalar_mode {d : ℂ} {x : Fin n → ℂ} (hd : ‖d‖ < δ) (hx : ‖x‖ < R/2)
    (e : Fin n → ℂ) (v g : ℝ → ℂ) (hvc : ContinuousOn v (Icc (0:ℝ) 1)) (c : ℂ) (h0 : v 0 = c)
    (he : ∀ t ∈ Ico (0:ℝ) 1, fderiv ℂ (fieldValue Q) (pathAt (C.path (d,x)) t) e = g t • e)
    (hv : ∀ t ∈ Ico (0:ℝ) 1, HasDerivWithinAt v (d * v t * g t) (Ici t) t) :
    fderiv ℂ (fun y => C.flow (d,y)) x (c • e) = v 1 • e := by
  let V := C.initialTangent d x (c • e)
  let D := fun t => d • fderiv ℂ (fieldValue Q) (pathAt (C.path (d,x)) t)
  have hc : Continuous D := continuous_const.smul (((continuous_iff_continuousAt.mpr
    (fun w => (fieldValue_analytic Q w).fderiv.continuousAt))).comp (continuous_pathAt _))
  obtain ⟨K,hK⟩ := isCompact_Icc.bddAbove_image (f:=fun t => ‖D t‖₊) hc.nnnorm.continuousOn
  have hlu (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : LipschitzWith K (D t) :=
    (D t).lipschitz.weaken (hK ⟨t,Ico_subset_Icc_self ht,rfl⟩)
  have hve (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : HasDerivWithinAt (fun s => v s • e)
      (D t (v t • e)) (Ici t) t := by
    have q := (hv _ ht).smul_const e
    simpa only [D,ContinuousLinearMap.smul_apply,map_smul,he _ ht,smul_smul,mul_assoc,mul_left_comm,mul_comm] using q
  have hinit : pathAt V 0 = v 0 • e := by rw [h0]; exact C.initialTangent_start hd hx _
  have H := ODE_solution_unique_of_mem_Icc_right (v:=fun t => D t) (s:=fun _ => Set.univ)
    (fun t ht => (hlu t ht).lipschitzOnWith) (continuous_pathAt V).continuousOn
    (fun t ht => C.initial_time_derivative hd hx _ ht) (fun _ _ => trivial)
    (hvc.smul continuousOn_const) hve (fun _ _ => trivial) hinit (show (1:ℝ) ∈ Icc 0 1 by simp)
  rw [C.initialTangent_end hd hx]
  simpa [V,pathAt,pathValue,timeClip,terminal,projIcc_of_mem] using H

end PredictiveMemory.LowerPulse
