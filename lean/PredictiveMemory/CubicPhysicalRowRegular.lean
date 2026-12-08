import PredictiveMemory.CubicPhysicalOrderedRow

noncomputable section
open Real Set Filter MeasureTheory Finset
namespace PredictiveMemory.CubicExperiment.PhaseGate
open BPhysical BPhysical.LeafError
variable {m : ℕ}
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

private theorem nonnegative_state (R : ReturnRow) (C : Cascade) (u : Input 1) :
    Continuous (fun q : ℝ => R.state u (max q 0)) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  let T := max q 0+1
  have hp : 0 ≤ T := by dsimp [T]; linarith only [le_max_right q 0]
  have gt : q < T := by dsimp [T]; linarith only [le_max_left q 0]
  have hc := (state_continuous R C u hp).comp_continuous
    ((continuous_id.max (continuous_const (y:=(0:ℝ)))).min (continuous_const (y:=T)))
    (fun x => ⟨le_min (le_max_right x 0) hp,min_le_right ..⟩)
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds gt] with y hy
  change R.state u (max y 0)=R.state u (min (max y 0) T)
  rw [min_eq_left (max_le hy.le hp)]

private theorem primitive_difference (f : ℝ → ℝ) (hf : Continuous f) {l r : X → ℝ} (hl : Continuous l)
    (hr : Continuous r) : Continuous (fun x => ∫ q in l x..r x, f q) := by
  let P := fun t => ∫ q in (0:ℝ)..t, f q
  have cp : Continuous P := intervalIntegral.continuous_primitive hf.intervalIntegrable 0
  exact ((cp.comp hr).sub (cp.comp hl)).congr fun x =>
    intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable 0 (r x)) (hf.intervalIntegrable 0 (l x))

private theorem primitive_modulation (R : ReturnRow) (C : Cascade) (u : Input 1) (a : Bool)
    {l r : X → ℝ} (hl : Continuous l) (hr : Continuous r) (pl : ∀ x, 0 ≤ l x) (pr : ∀ x, 0 ≤ r x) :
    Continuous (fun x => ∫ q in l x..r x,(R.law a).val (R.state u q)/8192) := by
  let f := fun q => (R.law a).val (R.state u (max q 0))/8192
  have cf : Continuous f := (tube_eval_continuous _ (nonnegative_state R C u) (fun q => R.state_mem u (le_max_right q 0))).div_const _
  apply (primitive_difference f cf hl hr).congr
  intro x
  apply intervalIntegral.integral_congr
  intro q hq
  change (R.law a).val (R.state u (max q 0))/8192=_
  rw [max_eq_left ((le_min (pl x) (pr x)).trans hq.1)]

theorem sample_regular (W : Wires m) (b : Mask m) (θ : ℝ) (u : Input 1) {l r : X → ℝ}
    (hl : Continuous l) (hr : Continuous r) : Regular (fun x => W.sample θ b u (l x) (r x)) := by
  have ev := (Regular.of_cont ((readField_continuous W.close u).comp hr)).add
    (((Regular.of_bound ((measurable_pi_apply 0).comp (measurable_subtype_coe.comp (inputRep u).property)) zero_le_one
       (Bilinear.signal_bound u)).comp hr).mul (Regular.of_cont ((readField_continuous W.input u).comp hr)))
  have cp : Continuous (fun x => exp (selectedMoment W θ b u (l x) (r x))) := by
    apply Continuous.rexp
    apply continuous_finset_sum
    intro i _
    have h := primitive_difference _ (readField_continuous (W.inner i) u) hl hr
    cases hb : b i <;> simp only [select,hb,Bool.false_eq_true,if_false,if_true,Wires.moment]
    · exact continuous_const
    · exact continuous_const.mul h
  exact ((Regular.of_cont ((readField_continuous W.enter u).comp hl)).mul ev).mul (Regular.of_cont cp)

theorem regular_row {m : ℕ} (R : ReturnRow) (C : Cascade) (w v : Wires m) (θ : ℝ) (bW bR : Mask m)
    (rates : Fin 4 → ℝ) (u : Input 1) (t : ℝ) : Regular (quad (project (rowKernel R w v θ bW bR rates u t))) := by
  let a := fun x : Quad => max x.1 0
  let b := fun x : Quad => max x.2.1 0
  let c := fun x : Quad => max x.2.2.1 0
  let d := fun x : Quad => max x.2.2.2 0
  have ha : Continuous a := by fun_prop
  have hb : Continuous b := by fun_prop
  have hc : Continuous c := by fun_prop
  have hd : Continuous d := by fun_prop
  have mW := primitive_modulation R C u false ha hb (fun x => le_max_right ..) (fun x => le_max_right ..)
  have mR := primitive_modulation R C u true hc hd (fun x => le_max_right ..) (fun x => le_max_right ..)
  have ret : Continuous (fun x => R.multiplier u (ends (a x) (c x)) (ends (b x) (d x))) := (mW.add mR).rexp
  have hor (z : ℝ) {s v : Quad → ℝ} (hs : Continuous s) (hv : Continuous v) :=
    Regular.of_cont (Continuous.rexp (continuous_const.mul (hv.sub hs)) (f:=fun x => -z*(v x-s x)))
  exact (hor _ hd continuous_const).mul ((hor _ hb hc).mul (((((hor _ ha hb).mul (hor _ hc hd)).mul
    (Regular.of_cont ret)).mul (sample_regular w bW θ u ha hb)).mul (sample_regular v bR θ u hc hd)))

end PredictiveMemory.CubicExperiment.PhaseGate
