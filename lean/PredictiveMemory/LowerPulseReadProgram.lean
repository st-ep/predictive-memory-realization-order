import PredictiveMemory.LowerPulseReadMode
import PredictiveMemory.LowerPulsePhysicalProgram
import PredictiveMemory.LowerFamilySamples
import PredictiveMemory.LowerFamilyRead

/-! A common chronological signed program gives an actual ReadSample for every
near-origin state. Its scalar probe is the terminal lifted reading observable. -/

noncomputable section
open Set Metric Filter MvPolynomial MeasureTheory
open scoped Topology NNReal
namespace PredictiveMemory.LowerFamily.PulseLift
open LowerPulse

def signedControl (s : Bool) : Control 1 :=
  ⟨fun _ => signedAmplitude s,fun _ => by cases s <;> norm_num [signedAmplitude]⟩

def signedInput (p : SignedProgram) : Input 1 :=
  Replay.programInput (p.map fun j => controlSegment j.2 (signedControl j.1))

def readEnd {n k : ℕ} (hk : 0<k) (p : SignedProgram) (ξ : Units n k) (z : Coord ℂ (extra n)) :=
  runSigned (fun s => (readChart hk ξ s).flow) z p

def baseEnd {n k : ℕ} (hk : 0<k) (p : SignedProgram) (ξ : Units n k) (z : Coord ℂ n) :=
  runSigned (fun s => (baseChart hk ξ s).flow) z p

def readProbe {n k : ℕ} (hk : 0<k) (p : SignedProgram) (ξ : Units n k) (x : State (n+1)) : ℝ :=
  (scaleRead (readEnd hk p ξ (seedRead (complexify _ x)))).re

private theorem mode_program {n k : ℕ} (hk : 0<k) (ξ : Units n k) (p : SignedProgram) (z : Coord ℂ (extra n))
    (hd : ∀ j ∈ p, (j.2:ℝ) < timeRadius n) (hz : ‖z‖ + (programDuration p:ℝ)*size n < (1/2:ℝ)/2) :
    AnalyticAt ℂ (baseEnd hk p ξ) (z ∘ xSlot) ∧ AnalyticAt ℂ (readEnd hk p ξ) z ∧
      baseEnd hk p ξ (z ∘ xSlot) = readEnd hk p ξ z ∘ xSlot ∧
      fderiv ℂ (baseEnd hk p ξ) (z ∘ xSlot) (scaleRead z • eFirst n) = scaleRead (readEnd hk p ξ z) • eFirst n := by
  induction p generalizing z with
  | nil => exact ⟨analyticAt_id,analyticAt_id,rfl,by change fderiv ℂ id _ _ = _; rw [fderiv_id]; rfl⟩
  | cons j p ih =>
    let C := baseChart hk ξ j.1
    let L := readChart hk ξ j.1
    let d : ℂ := (j.2:ℝ)
    let z' := L.flow (d,z)
    let f := fun y : Coord ℂ n => C.flow (d,y)
    let l := fun y : Coord ℂ (extra n) => L.flow (d,y)
    have hd' : ‖d‖ < timeRadius n := (Complex.norm_of_nonneg j.2.2).trans_lt (hd _ (by simp))
    have hz' : ‖z‖ < (1/2:ℝ)/2 := (le_add_of_nonneg_right (mul_nonneg (programDuration (j::p)).2 (size_pos n).le)).trans_lt hz
    have hznext : ‖z'‖ + (programDuration p:ℝ)*size n < (1/2:ℝ)/2 := by
      have e := L.flow_displacement hd' hz'
      change ‖z'-z‖ ≤ ‖d‖*size n at e
      have ds : ‖d‖ = (j.2:ℝ) := Complex.norm_of_nonneg j.2.2
      rw [ds] at e
      have hh := norm_add_le (z'-z) z
      rw [sub_add_cancel] at hh
      simp only [programDuration,List.map_cons,List.sum_cons,NNReal.coe_add,add_mul] at hz ⊢
      linarith
    obtain ⟨ha,hb,he,hD⟩ := ih z' (fun b hh => hd b (by simp [hh])) hznext
    have hstep : f (z ∘ xSlot) = z' ∘ xSlot := by
      have e := read_projection hk ξ j.1 z hd' hz'
      funext i; exact congrArg (fun y : PathState (n+1) => terminal _ y i) e
    have hbase : AnalyticAt ℂ f (z ∘ xSlot) := (C.flow_analytic hd' ((base_norm z).trans_lt hz')).comp
      (f:=fun y => (d,y)) (analyticAt_const.prod analyticAt_id)
    have hlift : AnalyticAt ℂ l z := (L.flow_analytic hd' hz').comp (f:=fun y => (d,y)) (analyticAt_const.prod analyticAt_id)
    have ha' := hstep.symm ▸ ha
    refine ⟨ha'.comp (f:=f) hbase,hb.comp (f:=l) hlift,?_,?_⟩
    · change baseEnd hk p ξ (f (z ∘ xSlot)) = readEnd hk p ξ z' ∘ xSlot
      rwa [hstep]
    · have h := (ha'.differentiableAt.hasFDerivAt.comp _ hbase.differentiableAt.hasFDerivAt).fderiv
      change fderiv ℂ (baseEnd hk p ξ ∘ f) _ _ = scaleRead (readEnd hk p ξ z') • eFirst n
      rw [h,ContinuousLinearMap.comp_apply,show fderiv ℂ f (z∘xSlot) (scaleRead z • eFirst n) =
        scaleRead z' • eFirst n from read_pulse_derivative hk ξ j.1 z hd' hz',hstep]
      exact hD

theorem physical_signed_field {n k : ℕ} (hk : 0<k) (ξ : Units n k) (s : Bool) (x : State (n+1)) :
    complexify _ ((unit hk ξ).field x (signedControl s)) = fieldValue (signedPulse ξ s) (complexify _ x) := by
  ext i
  change (((law ξ).field x (signedControl s) i:ℝ):ℂ) = evalField (signedPulse ξ s) _ i
  rw [law_field,signedPulse,add_eval,smul_eval]
  simp only [Pi.add_apply,Pi.smul_apply,evalA_complex,evalB_complex,smul_eq_mul,signedControl,complexify,ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,Complex.ofRealCLM_apply]
  have hp : polynomial ξ (complexify _ x) = ((polynomial ξ x:ℝ):ℂ) := polynomial_complex_ofReal ξ x
  change _ = _ + _ * (1/8 + if i=0 then polynomial ξ (complexify _ x) else 0)
  rw [hp]
  cases s <;> by_cases hi : i=0 <;> simp [hi,signedAmplitude,sign] <;> ring

private theorem complexify_norm {n : ℕ} (x : State n) : ‖complexify n x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr; intro i
  exact (Complex.norm_real (x i)).le.trans (norm_le_pi_norm x i)

def signed_read_sample {n k : ℕ} (hk : 0<k) (p : SignedProgram) {η : ℝ}
    (hη : η + (programDuration p:ℝ)*size n < (1/2:ℝ)/2)
    (hδ : (programDuration p:ℝ) < timeRadius n) :
    ReadSample (n:=n) hk η (signedInput p) (programDuration p) (readProbe hk p) := by
  let E := complexify (n+1)
  let U := (Complex.reCLM).comp (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) => ℂ) 0)
  let F := fun (ξ : Units n k) (x : State (n+1)) => U (baseEnd hk p ξ (E x))
  have hd (j : Bool×ℝ≥0) (hj : j∈p) : (j.2:ℝ) < timeRadius n := by
    have h : j.2 ≤ (p.map Prod.snd).sum := List.le_sum_of_mem (List.mem_map_of_mem hj)
    exact (show (j.2:ℝ) ≤ programDuration p by exact_mod_cast h).trans_lt hδ
  have hcalc (ξ : Units n k) (x : State (n+1)) (hx : ‖x‖≤η) := mode_program hk ξ p (seedRead (E x)) hd
    ((add_le_add ((seed_norm _).trans ((complexify_norm x).trans hx)) (le_refl _)).trans_lt hη)
  have hF (ξ : Units n k) (x : State (n+1)) (hx : ‖x‖≤η) :
      HasFDerivAt (F ξ) (U.comp (((fderiv ℂ (baseEnd hk p ξ) (E x)).restrictScalars ℝ).comp E)) x := by
    have hh := (hcalc ξ x hx).1
    rw [seed_base] at hh
    exact U.hasFDerivAt.comp x ((hh.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x E.hasFDerivAt)
  refine ⟨F,?_,fun ξ x hx => (hF ξ x hx).differentiableAt,?_,?_⟩
  · intro ξ x hx
    let Y := (unit hk ξ).trajectory x.val x.property (signedInput p)
    have init : Y 0 = x.val := (unit hk ξ).initial ..
    have H := program_physical (fun j : Bool×ℝ≥0 => signedPulse ξ j.1) (fun j => baseChart hk ξ j.1)
      Prod.snd (fun j => signedControl j.1) (fun j => physical_signed_field hk ξ j.1) [] [] p Y
      (by simpa [signedInput] using (unit hk ξ).solves x.val x.property (signedInput p)) hd
      (size_pos n).le (by simpa only [Replay.duration_nil,NNReal.coe_zero,init] using
        (add_le_add ((complexify_norm x.val).trans hx) (le_refl _)).trans_lt hη)
    have h' : baseEnd hk p ξ (E x.val) = complexify _ (Y (programDuration p)) := by
      simpa [baseEnd,runSigned,Replay.duration_nil,init,programDuration,E] using H
    change U (baseEnd hk p ξ (E x.val)) = Y (programDuration p) 0
    rw [h']; rfl
  · intro ξ x hx
    rw [(hF ξ x hx).fderiv]
    have e := (hcalc ξ x hx).2.2.2
    have e1 : scaleRead (seedRead (E x)) = 1 := by simp only [seedRead,scaleRead,embed_y,Pi.zero_apply,add_zero]
    rw [seed_base,e1,one_smul] at e
    change (fderiv ℂ (baseEnd hk p ξ) (E x) (E (Pi.single 0 1)) 0).re = _
    have ee : E (Pi.single 0 1) = eFirst n := by ext i; by_cases hi : i=0 <;> simp [E,complexify,eFirst,Pi.single_apply,hi]
    rw [ee,e]; simp [readProbe,eFirst,E]
  · intro ξ x hx
    have hb := (hcalc ξ x (mem_closedBall_zero_iff.mp hx)).2.1.continuousAt
    have hseed : Continuous (fun x : State (n+1) => seedRead (E x)) := by
      apply continuous_pi; intro i; refine Fin.addCases (m:=n+1) (n:=n+1) (fun j => ?_) (fun j => ?_) i
      · simpa [seedRead] using (continuous_apply j).comp E.continuous
      · simp only [seedRead,embed_y]; exact continuous_const
    have hscale : Continuous (@scaleRead n) := continuous_const.add (continuous_apply _)
    have hh : ContinuousAt (fun x : State (n+1) => readEnd hk p ξ (seedRead (E x))) x :=
      hb.comp (f:=fun x : State (n+1) => seedRead (E x)) hseed.continuousAt
    exact (Complex.continuous_re.continuousAt.comp (f:=fun x : State (n+1) => scaleRead (readEnd hk p ξ (seedRead (E x))))
      (hscale.continuousAt.comp (f:=fun x : State (n+1) => readEnd hk p ξ (seedRead (E x))) hh)).continuousWithinAt

end PredictiveMemory.LowerFamily.PulseLift
