import PredictiveMemory.LowerWriteOracle
import PredictiveMemory.LowerFamilyObservables
import Mathlib.Analysis.Analytic.Polynomial


/-! Uniform finite lists of chronological positive-time read and write programs
for every Walsh test and every transverse translation. -/
noncomputable section
open Set Metric Finset MvPolynomial Real Filter
open scoped Topology NNReal
namespace PredictiveMemory.LowerFamily.PulseLift
open LowerPulse LieExpr

def readResponse {n k : ℕ} (hk : 0<k) (ξ : Units n k) (x : Coord ℂ n) (p : SignedProgram) : ℝ :=
  (aeval (runSigned (fun s => (readChart hk ξ s).flow) (embed x 0) p) (readObs (1:Poly n))).re

def walshTarget {n k : ℕ} (S : Finset (Index n k)) (ξ : Units n k) (i : Fin (n+1)) : ℝ :=
  if i=0 then (-1:ℝ)^S.card*(1/8)*character S ξ else 0

def admissibleSamples (B g : ℝ) (a : List Sample) : Prop :=
  sampleWeight a ≤ B ∧ ∀ b∈a, (programDuration b.2:ℝ)≤g

structure ProbeFamilies {n k : ℕ} (hk : 0<k) (η B g ζ : ℝ) : Prop where
  walsh : ∀ S : Finset (Index n k), ∃ a : List Sample, admissibleSamples B g a ∧
    (∀ (ξ : Units n k) (x : Coord ℂ n), ‖x‖≤η →
      |character S ξ - sampleSum (readResponse hk ξ x) a| * sqrt (N n k)≤ζ) ∧
    ∀ (ξ : Units n k) (i : Fin (n+1)) (z : Coord ℂ (extra n)), ‖z‖≤η → S.Nonempty →
      |walshTarget S ξ i - sampleSum (writeSample hk ξ i z) a| * sqrt (N n k)≤ζ
  translation : ∀ j : Fin (n+1), ∃ a : List Sample, admissibleSamples B g a ∧
    ∀ (ξ : Units n k) (i : Fin (n+1)) (z : Coord ℂ (extra n)), ‖z‖≤η →
      |(if i=j then (1:ℝ) else 0) - sampleSum (writeSample hk ξ i z) a| * sqrt (N n k)≤ζ

end PredictiveMemory.LowerFamily.PulseLift
