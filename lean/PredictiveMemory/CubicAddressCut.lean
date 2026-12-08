import PredictiveMemory.CubicScore
import PredictiveMemory.Restart

/-! Exact forgetting of the two address poles after any genuine handoff.
The instantaneous terminal mark is compared almost everywhere, as required
for an arbitrary measurable input. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped NNReal
namespace PredictiveMemory.CubicExperiment
open Bilinear

theorem concat_signal_future (T : ℝ≥0) (a : Past 1 T) (v : Input 1) :
    ∀ᵐ s : ℝ, 0 ≤ s → signal (concat T a v) ((T:ℝ)+s) = signal v s := by
  have h : (inputRep (concat T a v)).val =ᵐ[volume.restrict (Ici 0)] (concatRaw T a v).val :=
    Quotient.mk_out (s := inputSetoid 1 _) (concatRaw T a v)
  rw [Filter.EventuallyEq,ae_restrict_iff' measurableSet_Ici] at h
  have hh := (measurePreserving_add_left (volume : Measure ℝ) (T:ℝ)).quasiMeasurePreserving.tendsto_ae h
  filter_upwards [hh] with s hs h0
  have hraw := hs (show (T:ℝ)+s ∈ Ici 0 from add_nonneg T.2 h0)
  have hafter : ¬ (T:ℝ)+s < T := by linarith
  have eqn := congrArg (fun q : Control 1 => q.val 0) hraw
  simpa [signal,concatRaw,Set.piecewise,hafter] using eqn

private theorem filter_after_cut (rate c : ℝ) (T : ℝ≥0) (a : Past 1 T) (v : Input 1)
    {t : ℝ} (ht : 0 ≤ t) :
    response rate 0 (fun s => c * signal (concat T a v) s) ((T:ℝ)+t) =
      exp (-rate*t) * response rate 0 (fun s => c*signal (concat T a v) s) T +
        response rate 0 (fun s => c*signal v s) t := by
  rw [response_restart _ _ _ _ _ (fun b d => (signal_int _ b d).const_mul _),
    response_duhamel rate (response ..),response_duhamel rate 0 (fun s => c*signal v s),
    mul_zero,zero_add]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [concat_signal_future T a v] with s hs hmem
  rw [uIoc_of_le ht] at hmem
  rw [hs hmem.1.le]

/-- Bounds on position and velocity differences from a freshly restarted
address, with constants independent of both the incoming and past inputs. -/
theorem address_after_cut (T : ℝ≥0) (a : Past 1 T) (v : Input 1) {t : ℝ} (ht : 0 ≤ t) :
    |position (concat T a v) ((T:ℝ)+t) - position v t| ≤ (3/2)*exp (-t) ∧
    |velocity (concat T a v) ((T:ℝ)+t) - velocity v t| ≤ exp (-t) := by
  let w := concat T a v
  have h₁ : firstAddress w ((T:ℝ)+t) = exp (-t)*firstAddress w T+firstAddress v t := by
    simpa [firstAddress,w,div_eq_inv_mul] using filter_after_cut 1 (1/2) T a v ht
  have h₂ : secondAddress w ((T:ℝ)+t) = exp (-2*t)*secondAddress w T+secondAddress v t := by
    simpa [secondAddress,w] using filter_after_cut 2 1 T a v ht
  obtain ⟨b₁,b₂⟩ := address_bounds w T.2
  have hdec : exp (-2*t) ≤ exp (-t) := exp_le_exp.mpr (by linarith)
  have b₁' : |exp (-t)*firstAddress w T| ≤ exp (-t)/2 := by
    rw [abs_mul,abs_of_pos (exp_pos _),div_eq_mul_inv]
    simpa only [one_div] using mul_le_mul_of_nonneg_left b₁ (exp_pos (-t)).le
  have b₂' : |exp (-2*t)*secondAddress w T| ≤ exp (-t)/2 := by
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_mul hdec b₂ (abs_nonneg _) (exp_pos _).le).trans_eq (by ring)
  change |(2*firstAddress w ((T:ℝ)+t)-secondAddress w ((T:ℝ)+t)) - position v t| ≤ _ ∧
    |(secondAddress w ((T:ℝ)+t)-firstAddress w ((T:ℝ)+t)) - velocity v t| ≤ _
  rw [h₁,h₂]
  unfold position velocity
  rw [show 2*(exp (-t)*firstAddress w T+firstAddress v t)-
    (exp (-2*t)*secondAddress w T+secondAddress v t)-(2*firstAddress v t-secondAddress v t) =
      2*(exp (-t)*firstAddress w T)-(exp (-2*t)*secondAddress w T) by ring,
    show exp (-2*t)*secondAddress w T+secondAddress v t-
      (exp (-t)*firstAddress w T+firstAddress v t)-(secondAddress v t-firstAddress v t)=
      (exp (-2*t)*secondAddress w T)-(exp (-t)*firstAddress w T) by ring]
  constructor
  · apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    linarith
  · exact (abs_sub _ _).trans (by linarith)

/-- The future instantaneous inputs cancel in the terminal marks. -/
theorem mark_after_cut (T : ℝ≥0) (a : Past 1 T) (v : Input 1) :
    ∀ᵐ t : ℝ, 0 ≤ t → |ScoreDesign.terminalMark (concat T a v) ((T:ℝ)+t) -
      ScoreDesign.terminalMark v t| ≤ 9 * exp (-t) := by
  filter_upwards [concat_signal_future T a v] with t hs ht
  obtain ⟨hp,hv⟩ := address_after_cut T a v ht
  unfold ScoreDesign.terminalMark
  rw [hs ht]
  rw [abs_le] at hp hv ⊢
  constructor <;> linarith [hp.1,hp.2,hv.1,hv.2]

end PredictiveMemory.CubicExperiment
