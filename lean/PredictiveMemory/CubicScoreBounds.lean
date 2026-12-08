import PredictiveMemory.CubicPhysicalExperiment
import PredictiveMemory.CubicScore

/-! Converting the actual score bounds into an eligible physical experiment,
including the loss in absolute tolerance from the positive population mean. -/
noncomputable section
open scoped NNReal
open Real Filter
namespace PredictiveMemory.CubicExperiment
open Replay

/-- The remaining estimates at a single integer scale. The same design is used
for the arbitrary-input scalar handoff, the prepared bank gain, and the
approximation by four-register terms. Here `mass` is H S U². -/
structure ScoreEstimates {k S : ℕ} (D : ScoreDesign k S) (d : ℕ) (mass error cost : ℝ) where
  hand : ℝ
  hand_nonneg : 0 ≤ hand
  message : (T : ℝ≥0) → Past 1 T → State 1
  predict : State 1 → Input 1 → ℝ≥0 → ℝ
  message_continuous : ∀ T a (τ : ℝ), 0 < τ → ∃ κ : ℝ, 0 < κ ∧
    ∀ b, pastDist a b < κ → dist (message T a) (message T b) < τ
  predict_continuous : ∀ v t, ContinuousOn (fun q => predict q v t) (attainable message)
  handoff : ∀ T a v t, |predict (message T a) v t - D.score (concat T a v) (T+t)| ≤ hand*mass
  bank : Bank d
  repetitions : ℕ
  gain : ℝ
  gain_large : 512*(hand+1)*mass < gain
  gain_bound : ∀ ps : List (WriteSphere d), ps.length = repetitions →
    gain ≤ D.score (programInput (bank.history true ps)) (repetitions*(bank.writeTime+bank.readTime)) -
      D.score (programInput (bank.history false ps)) (repetitions*(bank.writeTime+bank.readTime))
  expansion : BPhysical.HasRegisterExpansion D.score error cost

/-- The factor 128 connects the two absolute tolerances. Uniform approximation
is charged once at a cut and twice at the common final observation. -/
theorem ScoreEstimates.physical {k S d : ℕ} {D : ScoreDesign k S} {m e c : ℝ}
    (h : ScoreEstimates D d m e c) (hm : 0 < m) (he : e ≤ m) :
    ∃ (P : Ensemble 8 1) (εN : ℝ), 0 < εN ∧ digits εN ≤ c - log m ∧
      Nonempty (CubicPhysicalExperiment P εN d) := by
  obtain ⟨P,V,hV,hcost,hfit⟩ := h.expansion.realize
  have hV₀ := zero_lt_one.trans_le hV
  let K := 128*(h.hand+1)
  have hK : 1 ≤ K := by dsimp [K]; linarith [h.hand_nonneg]
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  let ε := K*m/V
  refine ⟨P,ε,div_pos (mul_pos hK₀ hm) hV₀,?_,?_⟩
  · simp only [ε, digits, one_div, log_inv, log_div (mul_pos hK₀ hm).ne' hV₀.ne',
      log_mul hK₀.ne' hm.ne']
    linarith [log_nonneg hK]
  · refine ⟨{ score := D.score, divisor := V, physicalError := e, handoffError := h.hand*m,
              gain := h.gain, divisor_pos := hV₀, approximates := hfit, encoder := h.message,
              decoder := h.predict, encoder_continuous := h.message_continuous,
              decoder_continuous := h.predict_continuous, handoff := h.handoff,
              handoff_budget := ?_, bank := h.bank, repetitions := h.repetitions,
              gain_bound := h.gain_bound, separation_budget := ?_ }⟩
    · change (h.hand*m+e)/V ≤ K*m/V/64
      field_simp
      dsimp [K]
      nlinarith [mul_nonneg h.hand_nonneg hm.le]
    · change 2*(K*m/V) < (h.gain-2*e)/V
      rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hV₀]
      dsimp [K]
      nlinarith [h.gain_large,mul_nonneg h.hand_nonneg hm.le]

/-- The common integer-scale hypotheses in the last subsection of Appendix I.
The width packing supplies d. A polynomial lower bound on H S U² pays
for its logarithm in the physical tolerance. -/
def ScoreFamily : Prop :=
  ∀ a : ℝ, 1 ≤ a → a < 3 →
    ∃ p b A C B : ℝ, a < p ∧ 0 ≤ b ∧ 0 < A ∧ 0 < C ∧ 0 ≤ B ∧
      ∀ᶠ N : ℕ in atTop, ∃ (k S d : ℕ) (D : ScoreDesign k S) (m e : ℝ),
        0 < m ∧ e ≤ m ∧ (N:ℝ)^(-B) ≤ m ∧ A*(N:ℝ)^p/(log N)^b ≤ d ∧
        Nonempty (ScoreEstimates D d m e (C*N*log N))

theorem physicalFamily_of_scoreFamily (family : ScoreFamily) : CubicPhysicalFamily := by
  intro a ha ha'
  obtain ⟨p,b,A,C,B,hp,hb,hA,hC,hB,hfamily⟩ := family a ha ha'
  refine ⟨p,b,A,C+B,hp,hb,hA,by linarith,?_⟩
  filter_upwards [hfamily,eventually_ge_atTop 2] with N hN hlarge
  obtain ⟨k,S,d,D,m,e,hm,he,hml,hd,⟨h⟩⟩ := hN
  obtain ⟨P,ε,hε,hcost,hE⟩ := h.physical hm he
  refine ⟨P,ε,d,hε,hcost.trans ?_,hd,hE⟩
  have hN₁ : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hN₀ := zero_lt_one.trans_le hN₁
  have hprice := log_le_log (rpow_pos_of_pos hN₀ (-B)) hml
  rw [log_rpow hN₀] at hprice
  have hext := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB hN₁) (log_nonneg hN₁)
  linarith

end PredictiveMemory.CubicExperiment
