import PredictiveMemory.BExperimentBanks
import PredictiveMemory.BPhysical
import PredictiveMemory.CubicIndex
import PredictiveMemory.FiniteOrders

/-! The handoff and bank experiment must apply to the *same* unnormalized
score on the *same* eight-state population. This is the interface at the end
of Appendix I. -/
noncomputable section
open scoped NNReal
namespace PredictiveMemory
open Replay CubicExperiment

/-- One bank experiment at its physical tolerance. All fields precede the
quantifier over predictors in `orders`. The scalar decoder has no cut-time
argument. The score gap is only required on executed write/read histories. -/
structure CubicPhysicalExperiment (P : Ensemble 8 1) (ε : ℝ) (d : ℕ) where
  score : Input 1 → ℝ≥0 → ℝ
  divisor : ℝ
  physicalError : ℝ
  handoffError : ℝ
  gain : ℝ
  divisor_pos : 0 < divisor
  approximates : BPhysical.Approximates P score divisor physicalError
  encoder : (T : ℝ≥0) → Past 1 T → State 1
  decoder : State 1 → Input 1 → ℝ≥0 → ℝ
  encoder_continuous : ∀ T a (τ : ℝ), 0 < τ → ∃ κ : ℝ, 0 < κ ∧
    ∀ b, pastDist a b < κ → dist (encoder T a) (encoder T b) < τ
  decoder_continuous : ∀ v t, ContinuousOn (fun q => decoder q v t) (attainable encoder)
  handoff : ∀ T a v t, |decoder (encoder T a) v t - score (concat T a v) (T+t)| ≤ handoffError
  handoff_budget : (handoffError + physicalError) / divisor ≤ ε/64
  bank : Bank d
  repetitions : ℕ
  gain_bound : ∀ ps : List (WriteSphere d), ps.length = repetitions →
    gain ≤ score (programInput (bank.history true ps)) (repetitions*(bank.writeTime+bank.readTime)) -
      score (programInput (bank.history false ps)) (repetitions*(bank.writeTime+bank.readTime))
  separation_budget : 2*ε < (gain-2*physicalError)/divisor

/-- The strict physical separation excludes every smaller online predictor,
even one designed for exactly this population and exactly this tolerance. -/
theorem CubicPhysicalExperiment.orders {P : Ensemble 8 1} {ε : ℝ} {d : ℕ}
    (E : CubicPhysicalExperiment P ε d) (hε : 0 ≤ ε) :
    staticOrder P (ε/64) ≤ 1 ∧ FiniteOnlineAtLeast P ε d := by
  classical
  have hhandoff := E.approximates.scalarHandoff E.divisor_pos E.encoder E.decoder
    E.encoder_continuous E.decoder_continuous E.handoff
  refine ⟨sInf_le ⟨1,hhandoff.mono E.handoff_budget,rfl⟩, ?_⟩
  let hex : ∃ r, OnlineFeasible P ε r :=
    ⟨_,(ensemble_exact_online P).mono hε⟩
  refine ⟨Nat.find hex,memoryOrder_eq_find hex,?_⟩
  by_contra! hr
  obtain ⟨Z,hZ⟩ := Nat.find_spec hex
  obtain ⟨u,v,he,hg⟩ := E.bank.colliding_inputs_of_signed_gap E.repetitions E.score
    E.gain E.gain_bound Z hr
  have hphys := E.approximates.gap E.divisor_pos hg
  exact (E.separation_budget.trans_le (hphys.trans (le_abs_self _))).not_ge
    (collision_diameter P ε Z hZ u v _ he)

/-- Remaining lower construction at integer scale. The cost and dimension
estimates include fixed constants and all powers of the logarithm. -/
def CubicPhysicalFamily : Prop :=
  ∀ a : ℝ, 1 ≤ a → a < 3 →
    ∃ p b A C : ℝ, a < p ∧ 0 ≤ b ∧ 0 < A ∧ 0 < C ∧
      ∀ᶠ N : ℕ in Filter.atTop, ∃ (P : Ensemble 8 1) (εN : ℝ) (d : ℕ),
        0 < εN ∧ digits εN ≤ C*N*Real.log N ∧
        A*(N:ℝ)^p / (Real.log N)^b ≤ d ∧ Nonempty (CubicPhysicalExperiment P εN d)

theorem indexedExperiments_of_physicalFamily (family : CubicPhysicalFamily) :
    CubicIndexedExperiments := by
  intro a ha ha'
  obtain ⟨p,b,A,C,hp,hb,hA,hC,hex⟩ := family a ha ha'
  refine ⟨p,b,A,C,hp,hb,hA,hC,?_⟩
  filter_upwards [hex] with N hN
  obtain ⟨P,ε,d,he,hcost,hsize,⟨E⟩⟩ := hN
  obtain ⟨hs,r,hr,hd⟩ := E.orders he.le
  exact ⟨P,ε,r,he,hcost,hs,hr,hsize.trans (by exact_mod_cast hd)⟩

end PredictiveMemory
