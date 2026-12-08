import PredictiveMemory.Model
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The statements in the introduction and the fixed-ratio assertion in
Section 3. These definitions name propositions. None assumes the proposition
it names. -/

noncomputable section

open Set Filter
open scoped Topology

namespace PredictiveMemory

def staticSup (n m : ℕ) (ε : ℝ) : ENat := ⨆ P : Ensemble n m, staticOrder P ε

def onlineSup (n m : ℕ) (ε : ℝ) : ENat := ⨆ P : Ensemble n m, onlineOrder P ε

def digits (ε : ℝ) : ℝ := Real.log (1 / ε)

def benchmark (n : ℕ) (ε : ℝ) : ℝ :=
  digits ε ^ ((n : ℝ) / (2 * (n : ℝ) + 1))

/-- Taking a logarithm requires a finite natural witness for the supremum.
There is no conversion of infinity to a default real. -/
def LogBetween (v : ENat) (lower upper : ℝ) : Prop :=
  ∃ k : ℕ, v = (k : ENat) ∧ lower ≤ Real.log (1 + (k : ℝ)) ∧
    Real.log (1 + (k : ℝ)) ≤ upper

/-- A one-input population witnesses both lower estimates at the same tolerance. -/
def ScalarLower (n : ℕ) : Prop :=
  ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ δ < 1 ∧
    ∀ ε : ℝ, 0 < ε → ε < δ → ∃ (P : Ensemble n 1) (s r : ℕ),
      staticOrder P ε = (s : ENat) ∧ onlineOrder P ε = (r : ENat) ∧
      c * benchmark n ε ≤ Real.log (1 + (s : ℝ)) ∧
      c * benchmark n ε ≤ Real.log (1 + (r : ℝ))

def TheoremA : Prop :=
  (∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ δ < 1 ∧
      ∀ ε : ℝ, 0 < ε → ε < δ →
        LogBetween (staticSup n m ε) (c * benchmark n ε) (C * benchmark n ε) ∧
        LogBetween (onlineSup n m ε) (c * benchmark n ε) (C * benchmark n ε)) ∧
  ∀ n : ℕ, 1 ≤ n → ScalarLower n

def FiniteOnlineAtLeast {n m : ℕ} (P : Ensemble n m) (ε : ℝ) (d : ℕ) : Prop :=
  ∃ k : ℕ, onlineOrder P ε = (k : ENat) ∧ d ≤ k

/-- One sequence of plants and tolerances, both chosen before c. -/
def TwoStateClause : Prop :=
  ∃ (P : ℕ → Ensemble 2 1) (ε : ℕ → ℝ),
    (∀ d, 0 < ε d) ∧ Tendsto ε atTop (𝓝 0) ∧
    (∀ d, FiniteOnlineAtLeast (P d) (ε d) d) ∧
    ∀ c : ℝ, 0 < c → ∀ᶠ d in atTop, staticOrder (P d) (c * ε d) = 1

/-- Stating least-upper-bound directly avoids any fallback value for an
unbounded or empty set of observed magnitudes. -/
def IsPeak {n m : ℕ} (P : Ensemble n m) (ρ : ℝ) : Prop :=
  IsLUB {z | ∃ (u : Input m) (t : NNReal), z = |output P u t|} ρ

def FixedRatioClause : Prop :=
  ∀ d : ℕ, ∃ (P : Ensemble 2 1) (ρ : ℝ), 0 < ρ ∧ IsPeak P ρ ∧
    staticOrder P (ρ / 2048) = 1 ∧ FiniteOnlineAtLeast P (ρ / 32) d

/-- `Q_n(ε)`: the largest online order at error `ε` among one-input populations
for which one number suffices at every handoff at error `ε/64`. -/
def conditionalSup (n : ℕ) (ε : ℝ) : ENat :=
  sSup {r | ∃ P : Ensemble n 1, staticOrder P (ε / 64) ≤ 1 ∧ onlineOrder P ε = r}

/-- First sentence of Theorem B. For every `n ≥ 1` and every `η > 0`, at every
sufficiently small `ε` the supremum `Q_n(ε)` is finite and at most `L^(3+η)`. -/
def CubicUpper : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ η : ℝ, 0 < η →
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∃ k : ℕ, conditionalSup n ε = (k : ENat) ∧
        (k : ℝ) ≤ digits ε ^ ((3 : ℝ) + η)

/-- Second sentence of Theorem B. For every `n ≥ 8` and every `η > 0`, at every
sufficiently small `ε` the supremum `Q_n(ε)` is finite and lies between
`L^(3-η)` and `L^(3+η)`. -/
def CubicSharp : Prop :=
  ∀ n : ℕ, 8 ≤ n → ∀ η : ℝ, 0 < η →
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∃ k : ℕ, conditionalSup n ε = (k : ENat) ∧
        digits ε ^ ((3 : ℝ) - η) ≤ (k : ℝ) ∧
        (k : ℝ) ≤ digits ε ^ ((3 : ℝ) + η)

def TheoremB : Prop := CubicUpper ∧ CubicSharp

end PredictiveMemory
