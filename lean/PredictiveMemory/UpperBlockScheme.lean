import PredictiveMemory.UpperBanks
import PredictiveMemory.UpperReconstruction

/-! A common register and its projected map for a physical unit. Every
hypothesis describes the same finite register ODE and its actual solution. -/
noncomputable section
open scoped NNReal
namespace PredictiveMemory.Upper

structure BlockScheme (n m d : ℕ) (delta eta : ℝ) where
  I : State d
  A : Control m → (State d →L[ℝ] State d)
  regular : LocallyLipschitz A
  K : ℝ≥0
  bound : ∀ u, ‖A u‖ ≤ K
  decode : NormalizedUnit n m → State d → Control n → State n
  continuous_decode : ∀ U, Continuous (fun p : State d × Control n => decode U p.1 p.2)
  ideal : Input m → ℝ → State d
  solves : ∀ u, Solves (fun x v => A v x) u (ideal u)
  initial : ∀ u, ideal u 0 = I
  approx : ∀ U (x : Control n) (u : Input m) (t : ℝ≥0), (t:ℝ) ≤ delta → ∀ j,
    |(U.trajectory x.val x.property u t) j - decode U (ideal u t) x j| ≤ eta

end PredictiveMemory.Upper
