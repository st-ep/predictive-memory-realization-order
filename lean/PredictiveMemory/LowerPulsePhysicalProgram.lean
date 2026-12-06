import PredictiveMemory.LowerPulsePhysical
import PredictiveMemory.LowerWriteSchedule

/-! A chronological sequence of genuine scalar pulses realizes the composition
of the corresponding charts on a single raw history, including arbitrary
preceding and following segments. -/

noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology NNReal
namespace PredictiveMemory.LowerPulse

def controlSegment (d : ℝ≥0) (u : Control 1) : Replay.Segment where
  duration := d
  value _ := u.val 0
  measurable_value := measurable_const
  bounded_value _ := u.property 0

theorem controlSegment_ae (pre post : List Replay.Segment) (d : ℝ≥0) (u : Control 1) :
    (Replay.programRaw (pre ++ controlSegment d u :: post)).val =ᵐ[
      volume.restrict (Icc (Replay.duration pre:ℝ) (Replay.duration pre+d))] fun _ => u := by
  let a : ℝ := Replay.duration pre
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=a) (b:=a+d)),
    ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (a+d))] with t ht hne
  apply Subtype.ext
  funext i
  change Replay.signal (pre ++ controlSegment d u :: post) t = u.val i
  rw [Replay.signal_append_after _ _ _ ht.1]
  have h : t - (Replay.duration pre:ℝ) < d := sub_lt_iff_lt_add.mpr (by simpa [a,add_comm] using lt_of_le_of_ne ht.2 hne)
  simp only [Replay.signal,controlSegment,h,if_true]
  exact congrArg u.val (Subsingleton.elim ..)

theorem program_physical {n : ℕ} {α : Type*} {F : State n → Control 1 → State n}
    (Q : α → Fin n → MvPolynomial (Fin n) ℝ) {R δ M : ℝ}
    (C : ∀ j, PulseChart (Q j) R δ M) (τ : α → ℝ≥0) (ctrl : α → Control 1)
    (hQ : ∀ j y, complexify n (F y (ctrl j)) = fieldValue (Q j) (complexify n y))
    (pre post : List Replay.Segment) (cs : List α) (Y : ℝ → State n)
    (hY : Solves F (Replay.programInput (pre ++ cs.map (fun j => controlSegment (τ j) (ctrl j)) ++ post)) Y)
    (hτ : ∀ j ∈ cs, (τ j:ℝ) < δ)
    (hM : 0 ≤ M) (hnear : ‖complexify n (Y (Replay.duration pre))‖ + ((cs.map τ).sum : ℝ)*M < R/2) :
    cs.foldl (fun x j => (C j).flow (((τ j:ℝ):ℂ),x)) (complexify n (Y (Replay.duration pre))) =
      complexify n (Y (Replay.duration pre+(cs.map τ).sum : ℝ≥0)) := by
  induction cs generalizing pre with
  | nil => simp
  | cons j cs ih =>
    let seg := controlSegment (τ j) (ctrl j)
    let pre' := pre ++ [seg]
    let tail := cs.map (fun j => controlSegment (τ j) (ctrl j))
    have hD : Replay.duration pre' = Replay.duration pre + τ j := by
      simp [pre',seg,Replay.duration,controlSegment]
    have hy : Solves F (Replay.programInput (pre ++ seg::(tail++post))) Y := by
      simpa [seg,tail,List.append_assoc] using hY
    have hx : ‖complexify n (Y (Replay.duration pre))‖ < R/2 := (le_add_of_nonneg_right (mul_nonneg ((List.map τ (j::cs)).sum).2 hM)).trans_lt hnear
    have hstep := (C j).physical (Replay.programRaw _) Y hy (Replay.duration pre) (τ j) (ctrl j)
      (controlSegment_ae pre (tail++post) (τ j) (ctrl j)) (hQ j) (hτ j (by simp)) hx
    have hy' : Solves F (Replay.programInput (pre' ++ tail ++ post)) Y := by
      simpa [pre',tail,seg,List.append_assoc] using hY
    have hdis := (C j).flow_displacement (z:=((τ j:ℝ):ℂ)) ((Complex.norm_of_nonneg (τ j).2).trans_lt (hτ _ (by simp))) hx
    have hj : ‖((τ j:ℝ):ℂ)‖ = (τ j:ℝ) := Complex.norm_of_nonneg (τ j).2
    rw [hstep,hj] at hdis
    have hnext := norm_add_le (complexify n (Y (Replay.duration pre + τ j)) - complexify n (Y (Replay.duration pre))) (complexify n (Y (Replay.duration pre)))
    rw [sub_add_cancel] at hnext
    have hbound : ‖complexify n (Y (Replay.duration pre'))‖ + ((cs.map τ).sum:ℝ)*M < R/2 := by
      rw [hD,NNReal.coe_add]; simp only [List.map_cons,List.sum_cons,NNReal.coe_add,add_mul] at hnear
      linarith
    have hh := ih pre' hy' (fun a ha => hτ a (by simp [ha])) hbound
    simp only [List.foldl_cons,hstep]
    simpa [hD,List.sum_cons,add_assoc] using hh

end PredictiveMemory.LowerPulse
