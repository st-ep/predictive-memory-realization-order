import PredictiveMemory.CubicPhysicalFactors
import PredictiveMemory.CubicOrderedScore
import Mathlib.MeasureTheory.Integral.Pi

/-! Integrate each independent interior label after the joint spatial
polynomial has been expanded. The first and last labels stay physical
insertion times. -/
noncomputable section
open Set Real MeasureTheory Finset
namespace PredictiveMemory.CubicExperiment.PhaseGate
open BPhysical ScoreDesign Separated

theorem tube_eval_continuous {β : Type*} [TopologicalSpace β] {n : ℕ} {B : ℝ} (f : TubeFunction n B)
    {X : β → State n} (hc : Continuous X) (hX : ∀ b, X b ∈ cube n) : Continuous (fun b => f.val (X b)) := by
  let bX := fun b (i : Fin n) => (X b i:ℂ)
  have hcomp := f.holo.continuousOn.comp_continuous (f:=bX)
    (continuous_pi fun i => Complex.continuous_ofReal.comp ((continuous_apply i).comp hc))
    (fun b => ⟨X b,hX b,fun i => by simp [bX]⟩)
  exact (Complex.continuous_re.comp hcomp).congr (fun b => by simp [Function.comp_def,bX,f.real_eq _ (hX b)])

def nonnegativeAddress (u : Input 1) (q : ℝ) := addresses u (max q 0)

theorem address_continuous (u : Input 1) : Continuous (addresses u) := by
  have hp := continuous_iff_continuousAt.mpr fun t => (position_hasDerivAt u t).continuousAt
  have hv := velocity_continuous u
  apply continuous_pi
  intro i; fin_cases i
  · exact (hp.add hv).congr (fun t => by change position u t+velocity u t=firstAddress u t; unfold position velocity; ring)
  · exact (hp.add (continuous_const.mul hv) (g:=fun t => 2*velocity u t)).congr
      (fun t => by change position u t+2*velocity u t=secondAddress u t; unfold position velocity; ring)

theorem addr_mem (u : Input 1) {q : ℝ} (hq : 0 ≤ q) : addresses u q ∈ cube 2 := by
  obtain ⟨ha,hb⟩ := address_bounds u hq
  intro i; fin_cases i
  · change |firstAddress u q| ≤ 1; linarith
  · change |secondAddress u q| ≤ 1; linarith

def readField {B : ℝ} (f : TubeFunction 2 B) (u : Input 1) (q : ℝ) := f.val (nonnegativeAddress u q)

theorem readField_continuous {B : ℝ} (f : TubeFunction 2 B) (u : Input 1) : Continuous (readField f u) :=
  tube_eval_continuous f ((address_continuous u).comp (continuous_id.max continuous_const)) (fun q => addr_mem u (le_max_right q 0))

theorem readField_abs {B : ℝ} (f : TubeFunction 2 B) (u : Input 1) (q : ℝ) : |readField f u q| ≤ B :=
  f.abs_val (addr_mem u (le_max_right q 0))

def flowField : TubeFunction 2 1 := (velocityField.scaled (1/4)).widen (by norm_num)
def markField : TubeFunction 2 1 := ((velocityField.scaled (-6/36)).add (positionField.scaled (-2/36))).widen (by norm_num)
def markInput : TubeFunction 2 1 := (oneField.scaled (1/36)).widen (by norm_num)

theorem flow_eval (u : Input 1) {q : ℝ} (hq : 0 ≤ q) : 8*readField flowField u q=2*velocity u q := by
  change 8*(1/4*velocityField.val (addresses u (max q 0)))=_
  rw [max_eq_left hq,velocity_eval]; ring

theorem mark_eval (u : Input 1) {q : ℝ} (hq : 0 ≤ q) :
    36*(readField markField u q+Bilinear.signal u q*readField markInput u q)=terminalMark u q := by
  change 36*((-6/36)*velocityField.val (addresses u (max q 0))+(-2/36)*positionField.val (addresses u (max q 0))+Bilinear.signal u q*(1/36*1))=_
  rw [max_eq_left hq,velocity_eval,position_eval]; unfold terminalMark; ring

def face (k : ℕ) (hk : 0 < k) (i : Fin (2*k-1)) : Fin (2*k+1) := ⟨i.val+1,by omega⟩

theorem split_labels {k : ℕ} (hk : 0 < k) (f : Fin (2*k+1) → ℝ) :
    ∏ i,f i=f 0*(∏ i,f (face k hk i))*f (Fin.last (2*k)) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Fin.prod_univ_castSucc]
    apply congrArg (fun v : ℝ => v*f (Fin.last (2*(k+1))))
    exact Fin.prod_univ_succ (n:=2*k+1) (fun i => f i.castSucc)

theorem build_edges {k : ℕ} (hk : 0 < k) (s t : ℝ) (v : Endpoint.Internal (2*k-1)) :
    buildArm k hk s t v 0=s ∧ buildArm k hk s t v (Fin.last (2*k))=t ∧
      ∀ i, buildArm k hk s t v (face k hk i)=v i := by
  cases k with
  | zero => omega
  | succ k => exact ⟨Endpoint.assemble_zero ..,Endpoint.assemble_last ..,fun _ => Endpoint.assemble_internal ..⟩

theorem box_product {m : ℕ} {s t : ℝ} (hst : s ≤ t) (f : Fin m → ℝ → ℝ) :
    (∫ p in Set.Icc (fun _ : Fin m => s) (fun _ => t), ∏ i,f i (p i)) = ∏ i, ∫ q in s..t,f i q := by
  have B : Set.Icc (fun _ : Fin m => s) (fun _ => t)=Set.univ.pi (fun _ : Fin m => Set.Icc s t) := by
    ext x
    simp only [Set.mem_Icc,Pi.le_def,Set.mem_univ_pi]; exact forall_and.symm
  rw [B,volume_pi,Measure.restrict_pi_pi,integral_fin_nat_prod_eq_prod]
  apply prod_congr rfl; intro i _
  rw [intervalIntegral.integral_of_le hst,integral_Icc_eq_integral_Ioc]

structure Wires (m : ℕ) where
  enter : TubeFunction 2 1
  rest : enter.val 0=0
  inner : Fin m → TubeFunction 2 1
  close : TubeFunction 2 1
  input : TubeFunction 2 1

def Wires.ofRow {k : ℕ} (hk : 0 < k) (field : Fin (2*k+1) → TubeFunction 2 1) : Wires (2*k-1) where
  enter := productField (field 0) flowField
  rest := by change (field 0).val 0 * ((1/4)*(0+ -1*0))=0; ring
  inner i := productField (field (face k hk i)) flowField
  close := productField (field (Fin.last (2*k))) markField
  input := productField (field (Fin.last (2*k))) markInput

def Wires.endValue {m : ℕ} (W : Wires m) (u : Input 1) (t : ℝ) :=
  readField W.close u t+Bilinear.signal u t*readField W.input u t

def Wires.moment {m : ℕ} (W : Wires m) (u : Input 1) (s t : ℝ) (i : Fin m) :=
  ∫ q in s..t,readField (W.inner i) u q

def Wires.value {m : ℕ} (W : Wires m) (u : Input 1) (s t : ℝ) :=
  readField W.enter u s*(∏ i,W.moment u s t i)*W.endValue u t

theorem Wires.moment_bound {m : ℕ} (W : Wires m) (u : Input 1) {s t : ℝ} (hst : s ≤ t) (i : Fin m) :
    |W.moment u s t i| ≤ t-s := by
  rw [Wires.moment,← Real.norm_eq_abs]
  simpa [abs_of_nonneg (sub_nonneg.mpr hst)] using
    intervalIntegral.norm_integral_le_of_norm_le_const (C:=(1:ℝ)) (f:=readField (W.inner i) u) (a:=s) (b:=t)
      (fun q _ => by simpa using readField_abs (W.inner i) u q)

end PredictiveMemory.CubicExperiment.PhaseGate
