import PredictiveMemory.BExperimentPhysicalOrdered
import PredictiveMemory.CubicWireScore

/-! Genuine measurable signal, signed endpoint insertions and the
continuously running return states satisfy the compact bounds used when
integrating the prepared and arbitrary histories. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped BigOperators Topology
namespace PredictiveMemory.CubicExperiment.PhaseGate
open BPhysical ScoreDesign Separated
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem reg_signal (u : Input 1) : Regular (Bilinear.signal u) :=
  Regular.of_bound ((measurable_pi_apply 0).comp (measurable_subtype_coe.comp (inputRep u).property))
    zero_le_one (Bilinear.signal_bound u)

theorem reg_mark (u : Input 1) : Regular (terminalMark u) := by
  have hp : Continuous (position u) := continuous_iff_continuousAt.mpr fun t => (position_hasDerivAt u t).continuousAt
  exact ((reg_signal u).sub (Regular.of_cont (continuous_const.mul (velocity_continuous u)))).sub
    (Regular.of_cont (continuous_const.mul hp))

theorem build_cont {k : ℕ} (hk : 0 < k) {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b)
    {v : X → Endpoint.Internal (2*k-1)} (hv : Continuous v) : Continuous (fun z => buildArm k hk (a z) (b z) (v z)) := by
  cases k with
  | zero => omega
  | succ n =>
    change Continuous (fun z => Endpoint.assemble (2*(n+1)-1) (a z) (b z) (v z))
    unfold Endpoint.assemble
    simp only [←Fin.insertNth_last',←Fin.insertNth_zero']
    exact hb.finInsertNth _ (ha.finInsertNth _ hv)

theorem reg_armBox {k S : ℕ} (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lane : ℝ) {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) : Regular (fun x => D.armBox u l lane (a x) (b x)) := by
  have hF : Continuous (D.arm u l lane) := by
    unfold arm atLabel
    exact ((D.span_cont.comp (by fun_prop)).abs).mul (continuous_finset_prod _ (fun i _ => D.cont_label u l lane i))
  let A (z : X × Endpoint.Internal (2*k-1)) := buildArm k D.depth_pos (a z.1) (b z.1) z.2
  have cA : Continuous A := build_cont _ (ha.comp continuous_fst) (hb.comp continuous_fst) continuous_snd
  apply Regular.box (f:=fun z => D.arm u l lane (A z)*terminalMark u (atLabel (A z) (2*k))) ha hb
  exact (Regular.of_cont (hF.comp cA)).mul ((reg_mark u).comp ((continuous_apply _).comp cA))

theorem moment_cont {m : ℕ} (W : Wires m) (u : Input 1) (i : Fin m) {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun z => W.moment u (a z) (b z) i) := by
  let f := readField (W.inner i) u
  have hi : ∀ q r, IntervalIntegrable f volume q r := fun _ _ => (readField_continuous ..).intervalIntegrable ..
  have h := intervalIntegral.continuous_primitive hi 0
  exact ((h.comp hb).sub (h.comp ha)).congr (fun x => by
    change (∫ z in (0:ℝ)..b x, f z)-(∫ z in (0:ℝ)..a x, f z)=∫ z in a x..b x, f z
    linarith only [intervalIntegral.integral_add_adjacent_intervals (hi 0 (a x)) (hi (a x) (b x))])

theorem reg_wires {m : ℕ} (W : Wires m) (u : Input 1) {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Regular (fun x => W.value u (a x) (b x)) ∧ ∀ θ : ℝ, Regular (fun x => W.replacedValue θ u (a x) (b x)) := by
  have en : Regular (fun x => W.endValue u (b x)) := (Regular.of_cont ((readField_continuous W.close u).comp hb)).add
    (((reg_signal u).comp hb).mul (Regular.of_cont ((readField_continuous W.input u).comp hb)))
  have op := Regular.of_cont ((readField_continuous W.enter u).comp ha)
  have mt := fun i => moment_cont W u i ha hb
  refine ⟨(op.mul (Regular.of_cont (continuous_finset_prod _ (fun i _ => mt i)))).mul en,fun θ => ?_⟩
  apply Regular.mul _ en
  apply Regular.mul op
  apply Regular.of_cont (continuous_finset_prod _ _)
  intro i _
  exact (((Real.continuous_exp.comp (continuous_const.mul (mt i))).sub continuous_const).div_const θ)

theorem reg_armValue {k : ℕ} (hk : 0 < k) (E : Expansion (Fin (2*k+1))) (u : Input 1) (θ : ℝ)
    {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b) : Regular (fun x => armValue hk E θ u (a x) (b x)) :=
  (Regular.of_cont continuous_const).mul (Regular.sum (fun i => (Regular.of_cont continuous_const).mul
    ((reg_wires (Wires.ofRow hk (E.field i)) u ha hb).2 θ)))

theorem return_state_cont (R : ReturnRow) (u : Input 1) : Continuous (fun x : ℝ => R.state u (max x 0)) := by
  let f (i : Fin 2) := fun q => readField (R.filter i) u q/8192
  have cf (i) : Continuous (f i) := (readField_continuous ..).div_const _
  have cr (i) : Continuous (Bilinear.response R.rate 0 (f i)) := by
    unfold Bilinear.response
    exact (by fun_prop : Continuous (fun t : ℝ => exp (-R.rate*t))).mul
      (continuous_const.add (intervalIntegral.continuous_primitive
        (fun a b => ((by fun_prop : Continuous (fun t : ℝ => exp (R.rate*t))).mul (cf i)).intervalIntegrable a b) 0))
  have id (i : Fin 2) (x : ℝ) : Bilinear.response R.rate 0 (fun q => (R.filter i).val (addresses u q)/8192) (max x 0)=
      Bilinear.response R.rate 0 (f i) (max x 0) := by
    unfold Bilinear.response
    congr 2
    apply intervalIntegral.integral_congr; intro q hq
    rw [uIcc_of_le (le_max_right ..)] at hq
    simp [f,readField,nonnegativeAddress,max_eq_left hq.1]
  have hc : Continuous (fun x : ℝ => max x 0) := continuous_id.max continuous_const
  apply continuous_pi; intro i
  fin_cases i
  · exact ((continuous_apply (0:Fin 2)).comp (address_continuous u)).comp hc
  · exact ((continuous_apply (1:Fin 2)).comp (address_continuous u)).comp hc
  · exact ((cr 0).comp hc).congr (fun x => (id 0 x).symm)
  · exact ((cr 1).comp hc).congr (fun x => (id 1 x).symm)

theorem return_eval_cont (P : ReturnRows.Table) (u : Input 1) {a b c d : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) (pa : ∀ x, 0 ≤ a x) (pb : ∀ x, 0 ≤ b x)
    (pc : ∀ x, 0 ≤ c x) (pd : ∀ x, 0 ≤ d x) :
    Continuous (fun x => P.eval u (ends (a x) (c x)) (ends (b x) (d x))) := by
  apply continuous_finset_sum _; intro i _
  apply continuous_const.mul
  let R := P.row i
  let f (e : Bool) := fun q : ℝ => (R.law e).val (R.state u (max q 0))/8192
  have cf (e) : Continuous (f e) := (tube_eval_continuous _ (return_state_cont R u) (fun _ => R.state_mem u (le_max_right ..))).div_const _
  have int (e) (a b : X → ℝ) (ha : Continuous a) (hb : Continuous b) (pa : ∀ x, 0 ≤ a x) (pb : ∀ x, 0 ≤ b x) :
      Continuous (fun x => ∫ t in a x..b x, (R.law e).val (R.state u t)/8192) := by
    have p := intervalIntegral.continuous_primitive (μ:=volume) (fun a b => (cf e).intervalIntegrable a b) 0
    apply ((p.comp hb).sub (p.comp ha)).congr
    intro x; dsimp only [Function.comp_apply]
    have h := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) ((cf e).intervalIntegrable 0 (a x)) ((cf e).intervalIntegrable (a x) (b x))
    rw [show (∫ z in (0:ℝ)..b x,f e z)-(∫ z in (0:ℝ)..a x,f e z)=∫ z in a x..b x,f e z by linarith only [h]]
    apply intervalIntegral.integral_congr; intro q hq
    dsimp [f]; rw [max_eq_left ((le_min (pa x) (pb x)).trans hq.1)]
  exact Real.continuous_exp.comp ((int false a b ha hb pa pb).add (int true c d hc hd pc pd))

end PredictiveMemory.CubicExperiment.PhaseGate
