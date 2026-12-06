import PredictiveMemory.LowerFinalAssembly
import PredictiveMemory.LowerPhysicalWrite

namespace PredictiveMemory

/-- The unrestricted memory law, including a single scalar-input lower
witness for both orders at each sufficiently small tolerance. -/
theorem theoremA_proved : PredictiveMemory.TheoremA := by
  apply theoremA_of_physical_writer
  intro n k hk ξ₀ η κ signal g hη hκ S oracle
  exact LowerFamily.PulseLift.writable_of_accessScales hk ξ₀ S hη hκ oracle

end PredictiveMemory
