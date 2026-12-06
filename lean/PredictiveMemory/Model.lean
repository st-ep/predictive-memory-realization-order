import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.ENat.Lattice
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.EMetricSpace.Lipschitz

/-! The model of Section 2. Time arguments exposed to encoders, decoders and
observers are nonnegative. Paths and measurable representatives use the real
line for the Bochner integral. Their values outside the time domain are unused. -/

noncomputable section

open Set MeasureTheory Filter
open scoped BigOperators NNReal ENNReal Topology

namespace PredictiveMemory

abbrev State (n : ℕ) := Fin n → ℝ

def cube (n : ℕ) : Set (State n) := {x | ∀ j, |x j| ≤ 1}

abbrev Control (m : ℕ) := ↥(cube m)
abbrev RawInput (m : ℕ) := {u : ℝ → Control m // Measurable u}

/-- A measurable representative may be defined arbitrarily outside the support of μ. -/
def inputSetoid (m : ℕ) (μ : Measure ℝ) : Setoid (RawInput m) where
  r u v := u.val =ᵐ[μ] v.val
  iseqv := ⟨fun _ => Filter.Eventually.of_forall fun _ => rfl,
    fun h => h.symm, fun h k => h.trans k⟩

abbrev Input (m : ℕ) :=
  Quotient (inputSetoid m (volume.restrict (Ici (0 : ℝ))))

abbrev Past (m : ℕ) (T : ℝ≥0) :=
  Quotient (inputSetoid m (volume.restrict (Icc (0 : ℝ) (T : ℝ))))

def inputOf {m : ℕ} (u : RawInput m) : Input m := Quotient.mk _ u

def pastOf {m : ℕ} (T : ℝ≥0) (u : RawInput m) : Past m T := Quotient.mk _ u

def inputRep {m : ℕ} (u : Input m) : RawInput m := u.out

def pastRep {m : ℕ} {T : ℝ≥0} (a : Past m T) : RawInput m := a.out

/-- Past before the cut, future with its own origin after the cut. -/
def concatRaw {m : ℕ} (T : ℝ≥0) (a : Past m T) (v : Input m) : RawInput m :=
  ⟨(Iio (T : ℝ)).piecewise (pastRep a).val
    (fun s => (inputRep v).val (s - T)),
    Measurable.piecewise measurableSet_Iio (pastRep a).property
      ((inputRep v).property.comp (measurable_id.sub measurable_const))⟩

def concat {m : ℕ} (T : ℝ≥0) (a : Past m T) (v : Input m) : Input m :=
  inputOf (concatRaw T a v)

/-- Finite products of reals have the sup norm in mathlib. -/
def pastDist {m : ℕ} {T : ℝ≥0} (a b : Past m T) : ℝ :=
  ∫ s in Icc (0 : ℝ) (T : ℝ),
    ‖((pastRep a).val s).val - ((pastRep b).val s).val‖

/-- Existence of a point of the real cube strictly within sup distance 1/4
is equivalent to the strict infimum condition on this nonempty cube. -/
def tube (n : ℕ) : Set (Fin n → ℂ) :=
  {z | ∃ x ∈ cube n, ∀ j, ‖z j - (x j : ℂ)‖ < 1 / 4}

def HasNormalizedExtension {n : ℕ} (f : State n → ℝ) : Prop :=
  ∃ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F (tube n) ∧
    (∀ z ∈ tube n, ‖F z‖ ≤ 20) ∧
    ∀ x ∈ cube n, F (fun j => (x j : ℂ)) = (f x : ℂ)

/-- This is the Euclidean distance, used only in the contraction hypothesis. -/
def euclideanDist {n : ℕ} (x y : State n) : ℝ :=
  Real.sqrt (∑ j, (x j - y j) ^ 2)

/-- A Carathéodory trajectory on [0,T]. Integrability is explicit since
the Bochner integral in Lean is a total function. The primitive identity at
every time implies absolute continuity and the differential equation a.e. -/
def SolvesThrough {n m : ℕ} (F : State n → Control m → State n)
    (u : Input m) (x : ℝ → State n) (T : ℝ≥0) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) (T : ℝ),
    IntegrableOn (fun s => F (x s) ((inputRep u).val s)) (Icc 0 t) ∧
    x t = x 0 + ∫ s in Icc (0 : ℝ) t, F (x s) ((inputRep u).val s)

def Solves {n m : ℕ} (F : State n → Control m → State n)
    (u : Input m) (x : ℝ → State n) : Prop :=
  ∀ T : ℝ≥0, SolvesThrough F u x T

structure UnitLaw (n m : ℕ) where
  drift : State n → State n
  actuator : Fin m → State n → State n
  readout : State n → ℝ

def UnitLaw.field {n m : ℕ} (U : UnitLaw n m) (x : State n)
    (u : Control m) : State n :=
  fun i => U.drift x i + ∑ j, u.val j * U.actuator j x i

/-- One unit. A global trajectory is supplied together with its integral
equation. Invariance and contraction are tested on arbitrary finite-horizon
solutions, not merely on this selected path. -/
structure NormalizedUnit (n m : ℕ) extends UnitLaw n m where
  drift_holo : ∀ i, HasNormalizedExtension (fun x => drift x i)
  actuator_holo : ∀ j i, HasNormalizedExtension (fun x => actuator j x i)
  readout_holo : HasNormalizedExtension readout
  drift_rest : drift 0 = 0
  readout_rest : readout 0 = 0
  trajectory : (x₀ : State n) → x₀ ∈ cube n → Input m → ℝ → State n
  initial : ∀ x₀ hx u, trajectory x₀ hx u 0 = x₀
  solves : ∀ x₀ hx u, Solves toUnitLaw.field u (trajectory x₀ hx u)
  invariant : ∀ u x T, x 0 ∈ cube n → SolvesThrough toUnitLaw.field u x T →
    x (T : ℝ) ∈ cube n
  contracts : ∀ u x y (s t : ℝ≥0), s ≤ t → x 0 ∈ cube n → y 0 ∈ cube n →
    SolvesThrough toUnitLaw.field u x t → SolvesThrough toUnitLaw.field u y t →
    euclideanDist (x t) (y t) ≤ Real.exp (-((t : ℝ) - s) / 2) * euclideanDist (x s) (y s)

structure Ensemble (n m : ℕ) where
  population : ℕ
  unit : Fin population → NormalizedUnit n m
  weight : Fin population → ℝ
  weight_pos : ∀ i, 0 < weight i
  weight_sum : ∑ i, weight i = 1

theorem zero_mem_cube (n : ℕ) : (0 : State n) ∈ cube n := by
  intro j
  simp

def output {n m : ℕ} (P : Ensemble n m) (u : Input m) (t : ℝ≥0) : ℝ :=
  ∑ i, P.weight i * (P.unit i).readout
    ((P.unit i).trajectory 0 (zero_mem_cube n) u t)

def cutOutput {n m : ℕ} (P : Ensemble n m) (T : ℝ≥0)
    (a : Past m T) (v : Input m) (t : ℝ≥0) : ℝ :=
  output P (concat T a v) (T + t)

def attainable {s m : ℕ} (E : (T : ℝ≥0) → Past m T → State s) : Set (State s) :=
  {q | ∃ T a, E T a = q}

def StaticFeasible {n m : ℕ} (P : Ensemble n m) (ε : ℝ) (s : ℕ) : Prop :=
  ∃ (E : (T : ℝ≥0) → Past m T → State s) (D : State s → Input m → ℝ≥0 → ℝ),
    (∀ T a (η : ℝ), 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ b, pastDist a b < δ → dist (E T a) (E T b) < η) ∧
    (∀ v t, ContinuousOn (fun q => D q v t) (attainable E)) ∧
    ∀ T a v t, |D (E T a) v t - cutOutput P T a v t| ≤ ε

/-- Only `State r` evolves. The entire vector field, initial state and
readout are chosen once for a particular plant and tolerance. -/
structure Predictor (r m : ℕ) where
  field : State r → Control m → State r
  regular : LocallyLipschitz (fun p : State r × Control m => field p.1 p.2)
  init : State r
  readout : State r → ℝ
  continuous_readout : Continuous readout
  trajectory : Input m → ℝ → State r
  initial : ∀ u, trajectory u 0 = init
  solves : ∀ u, Solves field u (trajectory u)

def OnlineFeasible {n m : ℕ} (P : Ensemble n m) (ε : ℝ) (r : ℕ) : Prop :=
  ∃ Z : Predictor r m, ∀ u t,
    |Z.readout (Z.trajectory u (t : ℝ≥0)) - output P u t| ≤ ε

/-- Empty feasibility sets give infinity. Otherwise this is the least
feasible dimension, including dimension zero. -/
def memoryOrder (feasible : ℕ → Prop) : ENat :=
  sInf ((fun k : ℕ => (k : ENat)) '' {k | feasible k})

def staticOrder {n m : ℕ} (P : Ensemble n m) (ε : ℝ) : ENat :=
  memoryOrder (StaticFeasible P ε)

def onlineOrder {n m : ℕ} (P : Ensemble n m) (ε : ℝ) : ENat :=
  memoryOrder (OnlineFeasible P ε)

end PredictiveMemory
