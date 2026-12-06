import PredictiveMemory.LowerPulseWriter
import Mathlib.Data.List.OfFn

/-! Every endpoint in the complex amplitude chart agrees with the reachable
state of the same actual bounded, fixed-switch scalar input. -/

noncomputable section
open Set Metric Filter MeasureTheory MvPolynomial
open scoped Topology NNReal
namespace PredictiveMemory.LowerFamily
open LowerPulse

private theorem fold_of_edges {E : Type*} {q : ℕ} (x : Fin (q+1) → E) (f : Fin q → E → E)
    (h : ∀ i, f i (x i.castSucc) = x i.succ) :
    (List.ofFn f).foldl (fun y g => g y) (x 0) = x (Fin.last q) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [List.ofFn_succ,List.foldl_cons]
    have h₀ : f 0 (x 0) = x (Fin.succ 0) := h 0
    rw [h₀]
    exact ih (fun i => x i.succ) (fun i => f i.succ) (fun i => h i.succ)

private theorem zero_schedule_fold {n q : ℕ} (τ : Fin q → ℝ≥0) (Y W : SchedulePath n q)
    (e : Y = (fun _ => constantPath _ 0) + scheduleIntegral _ τ W)
    (Q : Fin q → Fin n → MvPolynomial (Fin n) ℝ) {R δ M : ℝ} (C : ∀ i, PulseChart (Q i) R δ M)
    (hv : ∀ i s, pathValue (W i) s = fieldValue (Q i) (pathValue (Y i) s))
    (hτ : ∀ i, (τ i:ℝ)<δ) (hx : ∀ i, ‖pathValue (Y i) zeroTime‖ < R/2) :
    (List.ofFn (fun i : Fin q => fun x => (C i).flow (((τ i:ℝ):ℂ),x))).foldl (fun y g => g y) 0 = scheduleEnd n q Y := by
  cases q with
  | zero => rfl
  | succ q =>
    let cut : Fin (q+1+1) → Fin n → ℂ := Fin.cases (0 : Fin n → ℂ) (fun i : Fin (q+1) => terminal n (Y i))
    have e' (i : Fin (q+1)) (t : PulseTime) : pathValue (Y i) t = pathValue (scheduleIntegral n τ W i) t := by
      have H := congrArg (fun U : SchedulePath n (q+1) => pathValue (U i) t) e
      have e₀ : (fun _ : Fin (q+1) => constantPath n 0) = 0 := funext (fun _ => map_zero _)
      simpa only [e₀,zero_add] using H
    have hstart (i : Fin (q+1)) : cut i.castSucc = pathValue (Y i) zeroTime := by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ((e' 0 zeroTime).trans (scheduleIntegral_start τ W)).symm
      · change pathValue (Y j.castSucc) oneTime = pathValue (Y j.succ) zeroTime
        rw [e',e',scheduleIntegral_switch]
    have H := fold_of_edges cut (fun i x => (C i).flow (((τ i:ℝ):ℂ),x)) (fun i => by
      rw [hstart]
      exact congrArg (terminal n) (schedule_slot_chart τ Y W 0 e i (Q i) (C i) (hv i) (hτ i) (hx i)))
    exact H

def cellCtrl {j : ℕ} {ρ : ℝ} (hρ : ρ≤1) (a : Amplitudes j ρ) (c : WriteCell j) : Control 1 :=
  c.source.elim PulseLift.signedControl (slotControl hρ a)

theorem cell_segment_eq {j : ℕ} {ρ : ℝ} (hρ : ρ≤1) (a : Amplitudes j ρ) (c : WriteCell j) :
    cellSegment hρ a c = controlSegment c.duration (cellCtrl hρ a c) := by
  cases c with | mk d s => cases s <;> rfl

def amplitudeField {n k : ℕ} (ξ : Units n k) (u : ℝ) : Field n := A n + u • B ξ

theorem amplitude_field {n k : ℕ} (hk : 0<k) (ξ : Units n k) (u : Control 1) (x : State (n+1)) :
    complexify _ ((unit hk ξ).field x u) = fieldValue (amplitudeField ξ (u.val 0)) (complexify _ x) := by
  ext i
  change (((law ξ).field x u i:ℝ):ℂ) = evalField (amplitudeField ξ (u.val 0)) _ i
  rw [law_field,amplitudeField,add_eval,smul_eval]
  simp only [Pi.add_apply,Pi.smul_apply,evalA_complex,evalB_complex,smul_eq_mul]
  have hp : polynomial ξ (complexify _ x) = ((polynomial ξ x:ℝ):ℂ) := polynomial_complex_ofReal ξ x
  rw [hp]
  by_cases h : i=0 <;> simp [h,complexify]

def amplitudeChart {n k : ℕ} (hk : 0<k) (ξ : Units n k) (u : Control 1) :
    PulseChart (amplitudeField ξ (u.val 0)) (1/2) (PulseLift.timeRadius n) (PulseLift.size n) :=
  PulseLift.boundedChart _ fun z hz => by
    rw [amplitudeField,add_eval,smul_eval]
    have hu : ‖((u.val 0:ℝ):ℂ)‖ ≤ 1 := (Complex.norm_real _).le.trans (u.property 0)
    exact (local_field_bound hk ξ _ hu (hz.trans (by norm_num))).trans (by unfold PulseLift.size; linarith [Nat.cast_nonneg (α:=ℝ) n])

theorem writer_matches_raw {n k j : ℕ} (hk : 0<k) (ξ : Units n k) (cs : List (WriteCell j))
    (W : LocalWriter ξ cs) {ρ : ℝ} (hρ : ρ < 1) (a : Amplitudes j ρ)
    (hd : (((cs.map WriteCell.duration).sum:ℝ≥0):ℝ) < PulseLift.timeRadius n)
    (ht : (((cs.map WriteCell.duration).sum:ℝ≥0):ℝ)*PulseLift.size n < (1/2:ℝ)/2) :
    W.endpoint (embedAmplitude j a.val) = complexify _ ((unit hk ξ).trajectory 0 (zero_mem_cube _)
      (Replay.programInput (cs.map (cellSegment hρ.le a))) (cs.map WriteCell.duration).sum) := by
  let z := embedAmplitude j a.val
  have ha : ‖z‖ < 1 := ((embedAmplitude j).le_opNorm a.val).trans_lt (by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (embedAmplitude_norm _) (norm_nonneg _))
    rw [one_mul]; exact (mem_closedBall_zero_iff.mp a.property).trans_lt hρ)
  let Y := W.path z
  let V := scheduleVelocity (fun _ => A n) (fun _ => B ξ) (cellParams cs z,Y)
  let ctrl := cellCtrl hρ.le a
  let C := fun c : WriteCell j => amplitudeChart hk ξ (ctrl c)
  have hsize (c : WriteCell j) (hc : c∈cs) : (c.duration:ℝ) < PulseLift.timeRadius n := by
    exact (show (c.duration:ℝ) ≤ ((cs.map WriteCell.duration).sum : ℝ≥0) by
      exact_mod_cast (List.le_sum_of_mem (List.mem_map_of_mem hc) : c.duration ≤ (cs.map WriteCell.duration).sum)).trans_lt hd
  have H := zero_schedule_fold (cellDuration cs) Y V (W.integral z ha)
    (fun i => amplitudeField ξ ((ctrl (cs.get i)).val 0)) (fun i => C (cs.get i)) (fun i t => by
      rw [show pathValue (V i) t = _ from velocity_value (fun _ => A n) (fun _ => B ξ) _ i t]
      change _ = evalField (amplitudeField ξ _) _
      rw [amplitudeField,add_eval,smul_eval]
      change _ + cellParams cs z i • _ = _ + (((ctrl (cs.get i)).val 0:ℝ):ℂ) • _
      congr 2
      cases he : (cs.get i).source with
      | inl b => simp only [cellParams,ctrl,cellCtrl,he,Sum.elim_inl,PulseLift.signedControl]
      | inr a => simp only [cellParams,ctrl,cellCtrl,he,Sum.elim_inr,slotControl,z,embedAmplitude, ContinuousLinearMap.pi_apply,ContinuousLinearMap.comp_apply]; rfl)
    (fun i => hsize _ (List.get_mem ..)) (fun i => ((norm_pathValue _ _).trans (norm_le_pi_norm Y i)).trans_lt
      ((W.size z ha).trans (by norm_num)))
  let v := (unit hk ξ).trajectory 0 (zero_mem_cube _) (Replay.programInput (cs.map (cellSegment hρ.le a)))
  have h₀ : v 0 = 0 := (unit hk ξ).initial ..
  have em : cs.map (fun c => controlSegment c.duration (ctrl c)) = cs.map (cellSegment hρ.le a) := List.map_congr_left (fun c _ => (cell_segment_eq hρ.le a c).symm)
  have ih := program_physical (fun c => amplitudeField ξ ((ctrl c).val 0)) C WriteCell.duration ctrl (fun c => amplitude_field hk ξ (ctrl c)) [] [] cs v
    (by simpa only [List.nil_append,List.append_nil,em] using
      (unit hk ξ).solves 0 (zero_mem_cube _) (Replay.programInput (cs.map (cellSegment hρ.le a)))) hsize
    (PulseLift.size_pos _).le (by simpa [h₀] using ht)
  have e : List.ofFn (fun i : Fin cs.length => fun x => (C (cs.get i)).flow (((cellDuration cs i:ℝ):ℂ),x)) =
      cs.map (fun c => fun x => (C c).flow (((c.duration:ℝ):ℂ),x)) := by
    apply List.ext_getElem <;> simp [cellDuration]
  rw [e,List.foldl_map] at H
  exact H.symm.trans (by simpa [h₀,Function.comp_def] using ih)

theorem reached_pastOf {n m : ℕ} (U : NormalizedUnit n m) (r : RawInput m) (T : ℝ≥0) :
    reached U (pastOf T r) = U.trajectory 0 (zero_mem_cube n) (inputOf r) T := by
  let u := inputOf (pastRep (pastOf T r))
  have h₁ : (inputRep u).val =ᵐ[volume.restrict (Ici 0)] (pastRep (pastOf T r)).val := Quotient.mk_out (s:=inputSetoid m _) _
  have h₂ : (pastRep (pastOf T r)).val =ᵐ[volume.restrict (Icc 0 (T:ℝ))] r.val := Quotient.mk_out (s:=inputSetoid m _) _
  have h₃ : (inputRep (inputOf r)).val =ᵐ[volume.restrict (Ici 0)] r.val := Quotient.mk_out (s:=inputSetoid m _) _
  have H : (inputRep u).val =ᵐ[volume.restrict (Icc 0 (T:ℝ))] (inputRep (inputOf r)).val := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Ici_self (a:=(0:ℝ)) (b:=(T:ℝ))) h₁,h₂,
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Ici_self (a:=(0:ℝ)) (b:=(T:ℝ))) h₃] with b hb1 hb2 hb3
    exact hb1.trans (hb2.trans hb3.symm)
  exact unit_endpoint_unique U ((U.initial ..).trans (U.initial ..).symm) (U.initial .. ▸ zero_mem_cube n)
    ((U.solves 0 (zero_mem_cube n) u T).congr_input H) (U.solves 0 (zero_mem_cube n) (inputOf r) T)

theorem writeCell_time {j : ℕ} (cs : List (WriteCell j)) :
    ∑ i, (cellDuration cs i:ℝ) = (((cs.map WriteCell.duration).sum:ℝ≥0):ℝ) := by
  have e : List.ofFn (cellDuration cs) = cs.map WriteCell.duration := by
    apply List.ext_getElem <;> simp [cellDuration]
  exact_mod_cast (show (∑ i, cellDuration cs i) = (cs.map WriteCell.duration).sum by rw [← e,List.sum_ofFn])

theorem realWriter_reach {n k : ℕ} (hk : 0<k) (ell : ℝ≥0) (s : WritingSchedule)
    (W : ∀ ξ : Units n k, LocalWriter ξ (writeCells ell s)) {ρ : ℝ} (hρ : ρ<1)
    (hd : (scheduleDuration ell s:ℝ)<PulseLift.timeRadius n)
    (ht : (scheduleDuration ell s:ℝ)*PulseLift.size n < (1/2:ℝ)/2)
    (a : Amplitudes s.length ρ) (ξ : Units n k) :
    reached (unit hk ξ) (schedulePast hρ.le ell s a) = jointLocal (realWriter W a.val).ofLp ξ := by
  let cs := writeCells ell s
  let u := Replay.programInput (scheduleSegments hρ.le ell s a)
  let T := scheduleDuration ell s
  have H (b : Units n k) := writer_matches_raw hk b cs (W b) hρ a
    (by simpa only [cs,cells_duration] using hd) (by simpa only [cs,cells_duration] using ht)
  have local_eq (b : Units n k) : jointLocal (jointPath hk 0 (zero_mem_cube _) u T) b =
      (unit hk b).trajectory 0 (zero_mem_cube _) u T := by
    apply (jointPath_local hk 0 (zero_mem_cube _) u T b).trans
    exact congrArg (fun z : Control (n+1) => (unit hk b).trajectory z.val z.property u T)
      (show (⟨jointLocal 0 b,local_mem (zero_mem_cube _) b⟩ : Control (n+1)) = ⟨0,zero_mem_cube _⟩ from Subtype.ext (jointLocal_zero b))
  have he (b : Units n k) : (W b).endpoint (embedAmplitude _ a.val) = complexify _ (jointLocal (jointPath hk 0 (zero_mem_cube _) u T) b) := by
    rw [local_eq]
    simpa only [cs,cells_duration] using H b
  rw [schedulePast,reached_pastOf]
  change (unit hk ξ).trajectory 0 _ u T = _
  rw [← local_eq ξ]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have hh := congrArg (fun y : Coord ℂ n => (y 0).re) (he ξ)
    simp only [jointLocal,Fin.cases_zero,realWriter,realCoordinate,ContinuousLinearMap.comp_apply,ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.proj_apply,packWriter,firstIndex,Fin.addCases_left,ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_symm_apply,WithLp.ofLp_toLp,Complex.reCLM_apply]
    rw [Equiv.symm_apply_apply]
    exact hh.symm
  · have hh := congrArg (fun y : Coord ℂ n => (y j.succ).re) (he (fun _ => true))
    simp only [jointLocal,Fin.cases_succ,realWriter,realCoordinate,ContinuousLinearMap.comp_apply,ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.proj_apply,packWriter,transverseIndex,Fin.addCases_right,ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_symm_apply,WithLp.ofLp_toLp,Complex.reCLM_apply]
    exact hh.symm

end PredictiveMemory.LowerFamily
