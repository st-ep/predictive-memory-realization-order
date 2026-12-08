import PredictiveMemory.CubicDesignAtScale
import PredictiveMemory.BPhysical

/-! Physical approximation required for the single packed family used in
both the prepared histories and the arbitrary-cut assertion. -/
noncomputable section
open Real Filter
namespace PredictiveMemory.CubicExperiment.Packing

/-- The bandwidth, repetition count and requested inverse-polynomial error
are fixed before the smoothing accuracy and the normalization cost. -/
def PackedPhysicalExpansion : Prop :=
  ∀ {a : ℝ} (s : Scales a) (c : ℝ), 0 < c →
    (∀ m, ∑ j ∈ Finset.range m, SpatialBell.radius c s.β₀ j ≤ 1/4) →
    ∀ R : ℕ, 0 < R → ∀ B : ℝ, 0 < B →
      ∃ accuracy C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
        ∀ (hn : 1 < (N:ℝ)) (hs : 0 < count (2/100) (margin N) (width s N) s.k),
          BPhysical.HasRegisterExpansion
            (designAt s (-1/100) (2/100) c accuracy R N hn hs).score
            ((N:ℝ)^(-B)) (C*N*log N)
end PredictiveMemory.CubicExperiment.Packing
