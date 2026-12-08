import PredictiveMemory.CubicAllCuts
import PredictiveMemory.CubicBankKernels
import PredictiveMemory.CubicOrderedScore
import PredictiveMemory.CubicPhysicalFactors
import PredictiveMemory.BUpperChordDecoder
import PredictiveMemory.BUpperDetailedSlot
import PredictiveMemory.BUpperTransferSlot
import PredictiveMemory.BUpperCoarsePrograms
import PredictiveMemory.BUpperCoarseFlow
import PredictiveMemory.BExperimentBankCalendar
import PredictiveMemory.BExperimentBankOrders
import PredictiveMemory.BPhysicalFilterForcing
import PredictiveMemory.BPhysicalPhaseRate
import PredictiveMemory.BPhysicalPhaseGrowth
import PredictiveMemory.CubicBellTail
import PredictiveMemory.CubicBellSpectrum
import PredictiveMemory.CubicHandoffBudget
import PredictiveMemory.BUpperChordHolomorphy
import PredictiveMemory.CubicAddressCut
import PredictiveMemory.CubicRateSize
import PredictiveMemory.BExperimentBankDrives
import PredictiveMemory.BExperimentCycleMarkers
import PredictiveMemory.BPhysicalFilterSampling
import PredictiveMemory.BPhysicalReturnModulations
import PredictiveMemory.BUpperFeedback
import PredictiveMemory.BExperimentArray
import PredictiveMemory.BExperimentReturn
import PredictiveMemory.BExperimentDelay
import PredictiveMemory.BExperimentSpan
import PredictiveMemory.BExperimentSmoothing
import PredictiveMemory.CubicExponents
import PredictiveMemory.CubicScoreBounds
import PredictiveMemory.CubicOutputHandoff
import PredictiveMemory.CubicRateHandoff

/-! Reductions for Theorem B. TheoremB.lean supplies the two constructions
that appear as explicit arguments here. -/

namespace PredictiveMemory

theorem theoremB_of_feedback_cells_and_physical_family
    (cells : Cubic.FeedbackCellEstimate) (family : CubicPhysicalFamily) : TheoremB :=
  theoremB_of_halves (cubicUpper_of_recorders (Cubic.recorders_of_feedback_cells cells))
    (cubicLower_of_indexedExperiments (indexedExperiments_of_physicalFamily family))

theorem theoremB_of_feedback_cells_and_score_family
    (cells : Cubic.FeedbackCellEstimate) (family : CubicExperiment.ScoreFamily) : TheoremB :=
  theoremB_of_feedback_cells_and_physical_family cells
    (CubicExperiment.physicalFamily_of_scoreFamily family)

end PredictiveMemory
