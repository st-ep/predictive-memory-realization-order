import PredictiveMemory.BUpperChordIteration
import PredictiveMemory.BUpperFeedback
import PredictiveMemory.BUpperGlue

/-! Uniform extension of each real-history chord observable, including its
entire measured future and weighted population readout (Appendix G). -/
noncomputable section
open Set Metric
open scoped NNReal
namespace PredictiveMemory.Cubic

/-- The tube around the message parameter is independent of the population
size, past length, measurable input endpoints, future and observation time. -/
theorem chordHolomorphy_proved : ChordHolomorphy := by
  intro n _
  refine ⟨parameterRadius n,parameterRadius_pos n,fun P T a b v t => ?_⟩
  let A := concatRaw T a v
  let B := concatRaw T b v
  let S : ℝ := (T:ℝ)+t
  have hS : 0 ≤ S := add_nonneg T.2 t.2
  have unitChart (i : Fin P.population) (q : unitInterval) : ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f (ball (q.val:ℂ) (parameterRadius n)) ∧
      (∀ z ∈ ball (q.val:ℂ) (parameterRadius n), ‖f z‖ ≤ 20) ∧
      ∀ p : unitInterval, (p.val:ℂ) ∈ ball (q.val:ℂ) (parameterRadius n) →
        f p.val = ((P.unit i).readout (realChordState (P.unit i) A B p S) : ℂ) := by
    obtain ⟨Y,hY,hmem,htrace⟩ := chord_unit_chart (P.unit i) A B q hS
    obtain ⟨D,hD,hB,hR⟩ := (P.unit i).readout_holo
    refine ⟨D ∘ Y,hD.comp hY hmem,fun z hz => hB _ (hmem _ hz),fun p hp => ?_⟩
    change D (Y p.val) = _
    rw [htrace p hp]
    exact hR _ (realChordState_mem _ _ _ _ hS)
  choose f hhol hbound htrace using unitChart
  let chart (q : unitInterval) (z : ℂ) := ∑ i, (P.weight i:ℂ)*f i q z
  let g (p : unitInterval) : ℂ := cutOutput P T (chordPast a b p) v t
  apply glue_chord_balls (parameterRadius_pos n) g chart
  · intro q z hz
    exact DifferentiableWithinAt.fun_sum fun i _ => (hhol i q z hz).const_mul _
  · intro q z hz
    apply (norm_sum_le _ _).trans
    calc ∑ i, ‖(P.weight i:ℂ)*f i q z‖ ≤ ∑ i, P.weight i*20 := by
           apply Finset.sum_le_sum
           intro i _
           rw [norm_mul,Complex.norm_of_nonneg (P.weight_pos i).le]
           exact mul_le_mul_of_nonneg_left (hbound i q z hz) (P.weight_pos i).le
         _ = 20 := by rw [← Finset.sum_mul,P.weight_sum,one_mul]
  · intro q p hp
    simp only [chart,g,cutOutput,output,Complex.ofReal_sum,Complex.ofReal_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [htrace i q p hp]
    simp only [realChordState,A,B,concat_chordRaw,S,NNReal.coe_add]

end PredictiveMemory.Cubic
