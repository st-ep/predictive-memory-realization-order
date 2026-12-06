import PredictiveMemory.LowerPulseWriterReach
import PredictiveMemory.LowerWritePaths

/-! Amplitude-column derivatives of the concrete writer, on each slot and
after packing all local physical states into the joint Euclidean state. -/

noncomputable section
open Set Metric Filter MeasureTheory
open scoped NNReal Topology
namespace PredictiveMemory.LowerFamily
open LowerPulse PulseLift

def cellDirection {j : ℕ} (c : WriteCell j) (h : Fin j → ℂ) : ℂ := c.source.elim (fun _ => 0) h

theorem cellParams_derivative {j : ℕ} (cs : List (WriteCell j)) (a h : Fin j → ℂ) (i : Fin cs.length) :
    fderiv ℂ (cellParams cs) a h i = cellDirection (cs.get i) h := by
  let P := ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin cs.length => ℂ) i
  have D := P.hasFDerivAt.comp a (cellParams_analytic cs a).differentiableAt.hasFDerivAt
  have q := DFunLike.congr_fun D.fderiv h
  cases e : (cs.get i).source with
  | inl b =>
    have eq : P ∘ cellParams cs = fun _ => (signedAmplitude b : ℂ) := by funext y; change (cs.get i).source.elim _ y = _; rw [e]; rfl
    rw [eq,fderiv_const_apply] at q
    simpa only [cellDirection,e,Sum.elim_inl] using q.symm
  | inr l =>
    let L := ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin j => ℂ) l
    have eq : P ∘ cellParams cs = L := by funext y; change (cs.get i).source.elim _ y = _; rw [e]; rfl
    rw [eq,L.fderiv] at q
    simpa only [cellDirection,e,Sum.elim_inr] using q.symm

def LocalWriter.tangent {n k j : ℕ} {ξ : Units n k} {cs : List (WriteCell j)} (W : LocalWriter ξ cs)
    (h : Fin j → ℂ) := fderiv ℂ W.path 0 h

theorem LocalWriter.tangent_integral {n k j : ℕ} {ξ : Units n k} {cs : List (WriteCell j)} (W : LocalWriter ξ cs)
    (h : Fin j → ℂ) :
    W.tangent h = (fun _ => constantPath _ 0) + scheduleIntegral _ (cellDuration cs)
      (linearizedVelocity (fun _ => A n) (fun _ => B ξ) (cellParams cs 0)
        (fun i => cellDirection (cs.get i) h) (W.path 0) (W.tangent h)) := by
  let X : (Fin j → ℂ) → SchedulePath (n+1) cs.length := fun _ => fun _ => constantPath (n+1) 0
  have H := schedule_first_variation (fun _ => A n) (fun _ => B ξ) (cellDuration cs) X (cellParams cs) W.path
    (p:=0) (differentiableAt_const _) (cellParams_analytic cs 0).differentiableAt (W.analytic 0 (mem_ball_self zero_lt_one)).differentiableAt
    (by filter_upwards [ball_mem_nhds (0:Fin j → ℂ) zero_lt_one] with a ha using W.integral a (mem_ball_zero_iff.mp ha)) h
  have e : fderiv ℂ (cellParams cs) 0 h = fun i => cellDirection (cs.get i) h := funext (cellParams_derivative cs 0 h)
  rw [e] at H
  have e₀ : (fun _ : Fin cs.length => constantPath (n+1) 0) = 0 := funext (fun _ => map_zero _)
  simpa only [X,LocalWriter.tangent,fderiv_const_apply,ContinuousLinearMap.zero_apply,e₀] using H

theorem cell_baseline_field {n k j : ℕ} (ξ : Units n k) (cs : List (WriteCell j)) (i : Fin cs.length) :
    physicalVelocity (fun _ => A n) (fun _ => B ξ) (cellParams cs 0) i = fieldValue (eventField ξ (cellLabel (cs.get i))) := by
  funext z
  change _ + _ • _ = evalField (eventField ξ _) _
  cases e : (cs.get i).source with
  | inl b =>
    simp only [cellParams,cellLabel,e,Sum.elim_inl,eventField,signedPulse,add_eval,smul_eval]
    cases b <;> norm_num [signedAmplitude,sign] <;> rfl
  | inr l => simp only [cellParams,cellLabel,e,Sum.elim_inr,eventField,Pi.zero_apply,zero_smul,add_zero]; rfl

theorem LocalWriter.tangent_ode {n k j : ℕ} {ξ : Units n k} {cs : List (WriteCell j)} (W : LocalWriter ξ cs)
    (h : Fin j → ℂ) (i : Fin cs.length) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    HasDerivWithinAt (pathAt (W.tangent h i)) ((cellDuration cs i:ℝ) •
      (fderiv ℂ (fieldValue (eventField ξ (cellLabel (cs.get i)))) (pathAt (W.path 0 i) t) (pathAt (W.tangent h i) t) +
        cellDirection (cs.get i) h • fieldValue (B ξ) (pathAt (W.path 0 i) t))) (Ici t) t := by
  have H := slot_variational_derivative _ _ _ _ _ _ _ _ (W.tangent_integral h) i ht
  rwa [cell_baseline_field] at H

def stateRe (n : ℕ) : (Fin n → ℂ) →L[ℝ] State n := ContinuousLinearMap.pi fun i =>
  Complex.reCLM.comp (ContinuousLinearMap.proj i)

def localProjection {n k : ℕ} (ξ : Units n k) : WriteSpace (N n k+n) →L[ℝ] State (n+1) :=
  ContinuousLinearMap.pi fun i => EuclideanSpace.proj (localIndex ξ i)

theorem realWriter_local_derivative {n k : ℕ} (hk : 0<k) (ell : ℝ≥0) (s : WritingSchedule)
    (W : ∀ ξ : Units n k, LocalWriter ξ (writeCells ell s)) (ξ : Units n k)
    (hd : (scheduleDuration ell s:ℝ)<timeRadius n) (ht : (scheduleDuration ell s:ℝ)*size n<(1/2:ℝ)/2)
    (h : WriteSpace s.length) :
    jointLocal ((fderiv ℝ (realWriter W) 0 h).ofLp) ξ =
      stateRe _ (scheduleEnd _ _ ((W ξ).tangent (embedAmplitude _ h))) := by
  let c := writeCells ell s
  let E := embedAmplitude s.length
  let L := localProjection ξ
  let K := stateRe (n+1)
  have H : L ∘ realWriter W =ᶠ[𝓝 0] fun x => K ((W ξ).endpoint (E x)) := by
    filter_upwards [ball_mem_nhds (0 : WriteSpace s.length) (by norm_num : (0:ℝ)<1/2)] with x hx
    let b : Amplitudes s.length (1/2) := ⟨x,(mem_closedBall_zero_iff).mpr (mem_ball_zero_iff.mp hx).le⟩
    have hreach := realWriter_reach hk ell s W (by norm_num : (1/2:ℝ)<1) hd ht b ξ
    rw [schedulePast,reached_pastOf] at hreach
    have hw := writer_matches_raw hk ξ c (W ξ) (by norm_num : (1/2:ℝ)<1) b
      (by simpa only [c,cells_duration] using hd) (by simpa only [c,cells_duration] using ht)
    simp only [c,cells_duration] at hw
    have e := congrArg (stateRe (n+1)) hw
    ext i
    change realWriter W x (localIndex ξ i) = _
    rw [←localIndex_eq (realWriter W x).ofLp ξ i,←hreach]
    exact (congrFun e i).symm
  have ha := (realWriter_hessian W (a:=0) (by norm_num)).1
  have hleft := L.hasFDerivAt.comp 0 ha.hasFDerivAt
  have hW := ((scheduleEnd (n+1) c.length).hasFDerivAt.comp (0 : Fin s.length → ℂ)
    ((W ξ).analytic 0 (mem_ball_self zero_lt_one)).differentiableAt.hasFDerivAt).restrictScalars ℝ
  have hr := K.hasFDerivAt.comp 0 ((show HasFDerivAt (W ξ).endpoint _ (E 0) by simpa only [map_zero] using hW).comp 0 E.hasFDerivAt)
  have hh := DFunLike.congr_fun (hleft.unique (hr.congr_of_eventuallyEq H)) h
  ext i
  rw [localIndex_eq]
  exact congrFun hh i

end PredictiveMemory.LowerFamily
