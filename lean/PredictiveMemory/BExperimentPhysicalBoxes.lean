import PredictiveMemory.BExperimentPhysicalInputs

/-! Integrating a complete spatial expansion over every independent
interior label. Spatial atoms are evaluated on the common physical
addresses. The two endpoint times are held fixed. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped BigOperators Topology
namespace PredictiveMemory.CubicExperiment.PhaseGate
open BPhysical ScoreDesign Separated
variable {k S : ℕ}

def innerBox (m : ℕ) (b t : ℝ) := Icc (fun _ : Fin m => b) (fun _ => t)

theorem built_events (hk : 0 < k) {b t : ℝ} (hb : 0 ≤ b) (ht : b ≤ t) {y : Endpoint.Internal (2*k-1)}
    (hy : y ∈ innerBox (2*k-1) b t) : buildArm k hk b t y ∈ armEvents k := by
  cases k with
  | zero => omega
  | succ n =>
    obtain ⟨z,_,hh⟩ := (Endpoint.portion_chart (2*(n+1)-1) b t t y).mpr ⟨⟨hb.trans ht,le_rfl⟩,⟨hb,ht⟩,hy⟩
    change 0 ≤ atLabel (buildArm (n+1) _ b t y) 0 ∧ ∀ i, atLabel (buildArm (n+1) _ b t y) 0 ≤ buildArm (n+1) _ b t y i ∧ buildArm (n+1) _ b t y i ≤ atLabel (buildArm (n+1) _ b t y) (2*(n+1))
    rw [build_first,build_last]; exact ⟨hb,by simpa using hh⟩

def rowDensity (hk : 0 < k) (field : Fin (2*k+1) → TubeFunction 2 1) (u : Input 1)
    (b t : ℝ) (y : Endpoint.Internal (2*k-1)) :=
  let x := buildArm k hk b t y
  (∏ i, readField (field i) u (x i))*(signedFlow u x*terminalMark u t)

theorem rowDensity_cont (hk : 0 < k) (field : Fin (2*k+1) → TubeFunction 2 1) (u : Input 1) (b t : ℝ) :
    Continuous (rowDensity hk field u b t) := by
  let x (y : Endpoint.Internal (2*k-1)) := buildArm k hk b t y
  have c : Continuous x := build_cont hk continuous_const continuous_const continuous_id
  have ci (i) := (continuous_apply i).comp c
  apply Continuous.mul (continuous_finset_prod _ (fun i _ => (readField_continuous _ u).comp (ci i)))
  apply Continuous.mul _ continuous_const
  apply continuous_finset_prod _; intro i _
  split
  · exact continuous_const.mul ((velocity_continuous u).comp (ci i))
  · exact continuous_const

def momentArm (hk : 0 < k) (E : Expansion (Fin (2*k+1))) (u : Input 1) (b e : ℝ) :=
  boxPrice k * ∑ i,E.weight i*(Wires.ofRow hk (E.field i)).value u b e

def polyDensity (hk : 0 < k) (E : Expansion (Fin (2*k+1))) (u : Input 1) (b e : ℝ) (y : Endpoint.Internal (2*k-1)) :=
  ∑ i,E.weight i*rowDensity hk (E.field i) u b e y

theorem polyDensity_cont (hk : 0 < k) (E : Expansion (Fin (2*k+1))) (u : Input 1) (b e : ℝ) :
    Continuous (polyDensity hk E u b e) := continuous_finset_sum _ (fun i _ => continuous_const.mul (rowDensity_cont hk (E.field i) u b e))

theorem polyBox (hk : 0 < k) (E : Expansion (Fin (2*k+1))) (u : Input 1) {b e : ℝ} (hb : 0 ≤ b) (ht : b ≤ e) :
    (∫ y in innerBox (2*k-1) b e, polyDensity hk E u b e y) = momentArm hk E u b e := by
  have row (i : E.Atom) : (∫ y in innerBox (2*k-1) b e,rowDensity hk (E.field i) u b e y) =
      boxPrice k*(Wires.ofRow hk (E.field i)).value u b e := by
    apply Eq.trans _ (row_integral hk (E.field i) u hb ht)
    apply setIntegral_congr_fun measurableSet_Icc; intro y hy
    let x := buildArm k hk b e y
    have mem := built_events hk hb ht hy
    have hq (i) : 0 ≤ x i := mem.1.trans (mem.2 i).1
    simp [rowDensity,readField,nonnegativeAddress,x,hq]
  unfold polyDensity momentArm
  have hi (i : E.Atom) : IntegrableOn (fun y => E.weight i*rowDensity hk (E.field i) u b e y) (innerBox (2*k-1) b e) :=
    (continuous_const.mul (rowDensity_cont hk (E.field i) u b e)).continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_finset_sum _ (fun i _ => hi i)]
  simp only [integral_const_mul,row,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

theorem poly_eval {a c A : ℝ} {s : Scales a} {N : ℕ} (F : Table s c A N) (D : ScoreDesign s.k S)
    (E : Expansion (Fin (2*s.k+1))) (u : Input 1) (l : Fin S) (lane : ℝ) (h : ∀ x, E.value x=polynomialState F D l lane x)
    {b t : ℝ} (hb : 0 ≤ b) (ht : b ≤ t) (y : Endpoint.Internal (2*s.k-1)) (hy : y ∈ innerBox (2*s.k-1) b t) :
    let x := buildArm s.k D.depth_pos b t y
    polyDensity D.depth_pos E u b t y = polynomial F D u l lane x * (signedFlow u x*terminalMark u t) := by
  let x := buildArm s.k D.depth_pos b t y
  have mem := built_events D.depth_pos hb ht hy
  have q (i) : 0 ≤ x i := mem.1.trans (mem.2 i).1
  have eq := (h (fun i => addresses u (x i))).trans (polynomial_state_eval F D u l lane x)
  change (∑ i,E.weight i*((∏ j,readField (E.field i j) u (x j))*(signedFlow u x*terminalMark u t)))=_
  simp only [readField,nonnegativeAddress,max_eq_left (q _)]
  simp only [←mul_assoc,←Finset.sum_mul]
  simpa only [mul_assoc,x,Expansion.value] using congrArg (fun z => z*(signedFlow u x*terminalMark u t)) eq

def idealDensity (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lane b t : ℝ) (y : Endpoint.Internal (2*k-1)) :=
  D.arm u l lane (buildArm k D.depth_pos b t y)*terminalMark u t

theorem idealDensity_cont (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lane b t : ℝ) :
    Continuous (idealDensity D u l lane b t) := by
  have hF : Continuous (D.arm u l lane) := by
    unfold arm atLabel
    exact ((D.span_cont.comp (by fun_prop)).abs).mul (continuous_finset_prod _ (fun i _ => D.cont_label u l lane i))
  exact (hF.comp (build_cont D.depth_pos continuous_const continuous_const continuous_id)).mul continuous_const

theorem idealBox (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lane b t : ℝ) :
    (∫ y in innerBox (2*k-1) b t, idealDensity D u l lane b t y)=D.armBox u l lane b t := by
  simp only [innerBox,idealDensity,armBox,armMarked,build_last]

end PredictiveMemory.CubicExperiment.PhaseGate
