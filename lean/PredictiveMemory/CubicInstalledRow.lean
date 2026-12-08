import PredictiveMemory.CubicWireScore
import PredictiveMemory.CubicPoleSeries

noncomputable section
open Real MeasureTheory Set Finset
namespace PredictiveMemory.CubicExperiment.PhaseGate
open BPhysical ScoreDesign Packing
variable {m : ℕ}

def installedMod (R : ReturnRow) (a : Bool) (W : Wires m) (θ : ℝ) (b : Mask m) (hθ : 0 < θ)
    (hcap : 16384*m*θ ≤ 1) : TubeFunction 4 1 := by
  let c := fun i => if b i then 8192*θ else 0
  let U := TubeFunction.linearCombination (fun _ => 1) c (fun i => (W.inner i).first (by decide : 2 ≤ 4))
  apply ((R.modulation a).add U).widen
  have h (i) : |c i| * 1 ≤ 8192*θ := by dsimp [c]; split <;> simp [abs_of_pos hθ] <;> linarith
  have bound := sum_le_sum (s:=univ) (fun i _ => h i)
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at bound
  linarith only [bound,hcap]

def installed (R : ReturnRow) (w v : Wires m) (θ : ℝ) (bW bR : Mask m) (hθ : 0 < θ) (hcap : 16384*m*θ ≤ 1)
    (rate : Fin 4 → ℝ) (rates : ∀ i, rate i ∈ Set.Icc 1 2) : Cascade where
  rate := ![R.rate,R.rate,rate 0,rate 1,rate 2,rate 3]
  rate_mem i := by fin_cases i <;> first | exact R.rate_mem | exact rates _
  filter := R.filter
  filter_rest := R.filter_rest
  modW := installedMod R false w θ bW hθ hcap
  modR := installedMod R true v θ bR hθ hcap
  enter := w.enter
  enter_rest := w.rest
  closeW := w.close
  closeWInput := w.input
  openR := v.enter
  closeR := v.close
  closeRInput := v.input

def selectedMoment (W : Wires m) (θ : ℝ) (b : Mask m) (u : Input 1) (s t : ℝ) :=
  ∑ i,select (b i) (θ*W.moment u s t i)

theorem installed_mod_value (R : ReturnRow) (a : Bool) (W : Wires m) (θ : ℝ) (b : Mask m) (hθ hcap)
    (u : Input 1) {q : ℝ} (hq : 0 ≤ q) :
    (installedMod R a W θ b hθ hcap).val (R.state u q)/8192 =
      (R.law a).val (R.state u q)/8192+∑ i,select (b i) (θ*readField (W.inner i) u q) := by
  let X := R.state u q
  have id : (fun i : Fin 2 => X (i.castLE (by decide : 2 ≤ 4)))=addresses u q := by
    ext1 i; fin_cases i <;> rfl
  change ((R.modulation a).val X+∑ i,(if b i then 8192*θ else 0)*(W.inner i).val (fun j => X (j.castLE (by decide : 2 ≤ 4))))/8192=_
  rw [id,add_div,sum_div]
  apply congrArg (fun z : ℝ => (R.modulation a).val X/8192+z)
  apply sum_congr rfl; intro i _
  simp only [select,readField,nonnegativeAddress,max_eq_left hq]
  cases b i <;> simp <;> ring

theorem state_continuous (R : ReturnRow) (C : Cascade) (u : Input 1) {T : ℝ} (ht : 0 ≤ T) :
    ContinuousOn (R.state u) (Set.Icc 0 T) := by
  let E := R.applyTo C
  let v := E.trajectory u
  have hc : ContinuousOn v (Set.Icc 0 T) := Replay.solves_continuousOn (E.unit.solves 0 (zero_mem_cube 8) u ⟨T,ht⟩)
  have hp : ContinuousOn (fun t => firstCoords (by decide : 4 ≤ 8) (v t)) (Set.Icc 0 T) :=
    continuousOn_pi.mpr (fun i => (continuous_apply _).continuousOn.comp hc (fun _ _ => Set.mem_univ _))
  exact hp.congr fun t h => (R.trajectory_eq C u h.1).symm

theorem law_continuousOn (R : ReturnRow) (C : Cascade) (u : Input 1) (a : Bool) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) : ContinuousOn (fun q => (R.law a).val (R.state u q)) (Set.Icc s t) := by
  rw [continuousOn_iff_continuous_restrict]
  apply tube_eval_continuous
  · exact continuousOn_iff_continuous_restrict.mp ((state_continuous R C u (hs.trans hst)).mono (Set.Icc_subset_Icc_left hs))
  · intro q; exact R.state_mem u (hs.trans q.property.1)

theorem pole_factor (R : ReturnRow) (C : Cascade) (a : Bool) (W : Wires m) (θ : ℝ) (b : Mask m) (hθ hcap)
    (rate : ℝ) (u : Input 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    exp (∫ q in s..t, -rate+(installedMod R a W θ b hθ hcap).val (R.state u q)/8192) =
    exp (-rate*(t-s))*exp (∫ q in s..t,(R.law a).val (R.state u q)/8192)*
      exp (selectedMoment W θ b u s t) := by
  let f := fun q => (R.law a).val (R.state u q)/8192
  let g := fun (i : Fin m) q => (if b i then θ else 0)*readField (W.inner i) u q
  have hf : IntervalIntegrable f volume s t := ((law_continuousOn R C u a hs hst).div_const _).intervalIntegrable_of_Icc hst
  have hg (i) : IntervalIntegrable (g i) volume s t := (continuous_const.mul (readField_continuous (W.inner i) u)).intervalIntegrable ..
  have z : (∫ q in s..t, -rate+(installedMod R a W θ b hθ hcap).val (R.state u q)/8192) =
      ∫ q in s..t, -rate+(f q+∑ i,g i q) := by
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le hst] at hq
    dsimp only
    rw [installed_mod_value _ _ _ _ _ _ _ _ (hs.trans hq.1)]
    apply congrArg (-rate+·); apply congrArg (f q+·)
    apply sum_congr rfl; intro i _; dsimp [g,select]; split <;> simp
  have ig : IntervalIntegrable (fun q => ∑ i,g i q) volume s t := by
    rw [show (fun q => ∑ i,g i q) = ∑ i,g i by ext q; simp]
    exact IntervalIntegrable.sum univ (fun i _ => hg i)
  rw [z,intervalIntegral.integral_add (intervalIntegrable_const (c := -rate)) (hf.add ig),
    intervalIntegral.integral_add hf ig,
    intervalIntegral.integral_finset_sum (fun i _ => hg i),intervalIntegral.integral_const,exp_add,exp_add]
  have sel : (∑ i,∫ q in s..t,g i q)=selectedMoment W θ b u s t := by
    apply sum_congr rfl; intro i _; simp only [g,intervalIntegral.integral_const_mul,selectedMoment,select,Wires.moment]
    split <;> simp
  rw [sel]; simp [smul_eq_mul,f,mul_assoc,mul_comm,mul_left_comm]

end PredictiveMemory.CubicExperiment.PhaseGate
