import PredictiveMemory.BUpperLibrary
import PredictiveMemory.BUpperPerturbation
import PredictiveMemory.BUpperBudget
import PredictiveMemory.CubicBounds

/-! The feedback-cell estimate and its implication for the upper exponent.
BUpperRealPredictor and BUpperPricingData supply the estimate. -/

noncomputable section
open Real Filter
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

/-- A dimension-zero handoff has an actual constant-output simulator at
the same absolute tolerance. -/
theorem online_zero_of_static_zero {n m : ℕ} {δ : ℝ} {P : Ensemble n m}
    (hs : StaticFeasible P δ 0) : OnlineFeasible P δ 0 := by
  obtain ⟨q,hq⟩ := (staticFeasible_zero_iff_constant P δ).mp hs
  let Z : Predictor 0 m := {
    field := fun _ _ => 0
    regular := LocallyLipschitz.const _
    init := 0
    readout := fun _ => q
    continuous_readout := continuous_const
    trajectory := fun _ _ => 0
    initial := fun _ => rfl
    solves := fun _ _ _ _ => ⟨MeasureTheory.integrable_zero _ _ _, by simp⟩
  }
  exact ⟨Z,hq⟩

/-- Uniform analytic continuation of the *observable* along a chord
of real histories (Appendix G, Lemma G.1). The tube radius is chosen before
the population, the past duration and every future observation. -/
def ChordHolomorphy : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ (P : Ensemble n 1) (T : ℝ≥0) (a b : Past 1 T) (v : Input 1) (t : ℝ≥0),
    let V := ⋃ p : unitInterval, Metric.ball ((p.val : ℝ) : ℂ) ρ
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F V ∧ (∀ z ∈ V, ‖F z‖ ≤ 20) ∧
      ∀ p : unitInterval, F p.val = (cutOutput P T (chordPast a b p) v t : ℂ)

/-- A sufficient fixed-degree version of the cell estimate in Appendices G–H.
At `H = 8L`, the restart term is O(exp(-2L)). The mass condition below
makes the total charged correction smaller than the prescribed fraction of
the handoff error, after taking C large at each fixed n and q. The number
of detailed and transfer registers is O_{n,q}(L B), absorbed by O_{n,q}(B²).
The function e bounds the present readout error and can be the maximum of
the test discrepancies. Only the strict earlier-time premise is required. -/
def FeedbackCellEstimate : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 1 ≤ C ∧
    ∀ L : ℝ, C ≤ L → ∀ B : ℕ, L ≤ B →
      C * L^(3*q) ≤ (B:ℝ)^(2*(q-1)) →
      ∀ (P : Ensemble n 1) (T : ℝ≥0) (a b : Past 1 T),
      ChordLibrary P (exp (-L)/64) a b →
      ∃ (r : ℕ) (Z : Predictor r 1), (r:ℝ) ≤ C*(B:ℝ)^2 ∧
        ∀ u : Input 1, ∃ e : ℝ≥0 → ℝ, Continuous e ∧
          (∀ t : ℝ≥0, |Z.readout (Z.trajectory u t) - output P u t| ≤ e t) ∧
          ∀ t, (∀ s < t, e s < exp (-L)/64) → e t < exp (-L)/64

theorem recorders_of_feedback_cells (cells : FeedbackCellEstimate) : CubicRecorderBound := by
  intro n hn η hη
  obtain ⟨q,hq,hbud⟩ := fixed_degree_budget hη
  obtain ⟨C,hC,hcells⟩ := cells n hn q hq
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hbud C hC)
  let H := max A C
  have hH : 0 < H := zero_lt_one.trans_le (hC.trans (le_max_right _ _))
  refine ⟨exp (-H),exp_pos _,exp_lt_one_iff.mpr (neg_lt_zero.mpr hH),fun ε hε hsmall P hs => ?_⟩
  let L := digits ε
  have hL : H < L := by
    simpa [L,digits,one_div] using neg_lt_neg (show log ε < -H from
      (log_lt_log hε hsmall).trans_eq (log_exp _))
  have he : exp (-L) = ε := by simp [L,digits,one_div,exp_log hε]
  obtain ⟨B,hB,hmass,hcost⟩ := hA L ((le_max_left _ _).trans hL.le)
  obtain ⟨T,a,b,⟨library⟩⟩ := representative_library (δ:=ε/64) (by positivity) hs
  obtain ⟨r,Z,hprice,hZ⟩ := hcells L ((le_max_right _ _).trans hL.le) B hB hmass P T a b
    (by simpa only [he] using library)
  refine ⟨r,⟨Z,fun u t => ?_⟩,hprice.trans hcost⟩
  obtain ⟨e,hc,herr,hstep⟩ := hZ u
  have h := first_error hc hstep t
  rw [he] at h
  exact (herr t).trans (by linarith)

end PredictiveMemory.Cubic
