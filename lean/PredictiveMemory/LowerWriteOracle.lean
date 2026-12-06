import PredictiveMemory.LowerFamilyCharts
import PredictiveMemory.LowerFamilySamples
import PredictiveMemory.LowerJointInverse

/-! The short-program writing test on the actual centered local row charts. -/
noncomputable section
open Set Metric Matrix MvPolynomial
open scoped NNReal
namespace PredictiveMemory.LowerFamily.PulseLift
open LowerPulse

def basisRow {n : ℕ} (i : Fin (n+1)) : State (n+1) := Pi.single i 1

theorem basisRow_bound {n : ℕ} (i : Fin (n+1)) : ‖basisRow i‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  by_cases h : j=i <;> simp [basisRow,Pi.single_apply,h]

abbrev RowStarts (n k : ℕ) := Units n k → Fin (n+1) → Coord ℂ (extra n)

def writeSample {n k : ℕ} (hk : 0<k) (ξ : Units n k) (i : Fin (n+1))
    (x : Coord ℂ (extra n)) (p : SignedProgram) : ℝ :=
  (aeval (runSigned (fun s => (writeChart hk ξ (basisRow i) (basisRow_bound i) s).flow) x p)
    (writeObs (basisRow i) (B ξ))).re

/-- One common signed chronological program detects the unit test direction
in the assembled physical coordinates. The marginal starting points may
differ between local observables. -/
def WritingOracle {n k : ℕ} (hk : 0<k) (ξ₀ : Units n k) (η κ : ℝ) (g : ℝ≥0) : Prop :=
  ∀ z : RowStarts n k, (∀ ξ i, ‖z ξ i‖ ≤ η) → (∀ ξ i j, (z ξ i j).im=0) →
    ∀ a : Joint n k, a ⬝ᵥ a=1 → ∃ p : SignedProgram, programDuration p ≤ g ∧
      κ ≤ |a ⬝ᵥ (fun j => writeSample hk (selectedUnit ξ₀ j) (selectedCoord n k j)
        (z (selectedUnit ξ₀ j) (selectedCoord n k j)) p)|

end PredictiveMemory.LowerFamily.PulseLift
