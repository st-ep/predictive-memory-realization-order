import PredictiveMemory.BUpperRealPredictor
import PredictiveMemory.CubicPackedLower

/-! The cubic memory law for all finite, single-input populations in the
model. The same dimension budget holds for every eligible population. -/
namespace PredictiveMemory

theorem cubicUpper_proved : CubicUpper :=
  cubicUpper_of_recorders (Cubic.recorders_of_feedback_cells
    (Cubic.feedback_cells_of_priced_windows Cubic.priced_window_recorders_proved))

theorem theoremB_proved : TheoremB :=
  theoremB_of_halves cubicUpper_proved CubicExperiment.Packing.cubicLower_proved

end PredictiveMemory
