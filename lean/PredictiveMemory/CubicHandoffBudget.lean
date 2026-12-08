import PredictiveMemory.CubicScoreCut
import PredictiveMemory.CubicScoreBounds
import PredictiveMemory.CubicOutputHandoff

/-! Actual all-cut error with the fixed window and the normalized scalar
encoder taken from the physical realization. -/
noncomputable section
open Set MeasureTheory Real Filter
open scoped NNReal ENNReal
namespace PredictiveMemory.CubicExperiment.ScoreDesign
variable {k S : ℕ}

def windowLength : ℝ := 1/1000
def gateSpeed : ℝ := 1/20
def laneBand : ℝ := 1/200
def stripFactor (k : ℕ) (K B : ℝ) := K*delayWindowCost windowLength*(widthConstant k gateSpeed windowLength B)^2

theorem stripFactor_nonneg (k : ℕ) {K B : ℝ} (hK : 0 ≤ K) : 0 ≤ stripFactor k K B := by
  unfold stripFactor delayWindowCost
  apply mul_nonneg _ (sq_nonneg _)
  exact mul_nonneg hK (mul_nonneg (by norm_num) (tsum_nonneg fun i => by unfold shellWeight; positivity))

theorem strip_mass (D : ScoreDesign k S) {tail H K B : ℝ} (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1)
    (hI : Integrable D.bell) (htail : 0 ≤ tail)
    (hoff : ∀ z lane : ℝ, lane ∈ ({4/100,5/100}:Set ℝ) → laneBand < |z-lane| →
      D.bell ((z-lane)/D.velocityWidth) ≤ tail)
    (span : ∀ t : ℝ, 0 ≤ t → |D.span t| ≤ exp (-t))
    (hK : 0 ≤ K) (delay : ∀ q : ℝ, 0 ≤ q → |D.delay q| ≤ K*(1/(1+|q-H|)^4))
    (hM : ∫ z, D.bell z ≤ B) (hsmall : ∀ j ≤ k, windowLength*tail ≤ D.width j)
    (u : Input 1) (l : Fin S) (q : ℝ) :
    (∫⁻ x in (fun x : Times k => atLabel x.2 (2*k)) ⁻¹' Icc (q-windowLength) q,D.pairDensity u l x) ≤
      ENNReal.ofReal (stripFactor k K B*D.widthMass^2) := by
  have f := D.leaf_window_size u l hB hI (show 0 < gateSpeed by norm_num [gateSpeed])
    htail (show 0 < windowLength by norm_num [windowLength])
    (show gateSpeed ≤ 2*(4/100-laneBand-2*windowLength) by norm_num [gateSpeed,laneBand,windowLength])
    hoff span hK delay hM hsmall q
  apply f.trans
  have hc : 0 ≤ delayWindowCost windowLength := by
    unfold delayWindowCost; apply mul_nonneg (by norm_num); exact tsum_nonneg fun _ => by unfold shellWeight; positivity
  have w : 0 ≤ D.widthMass := mul_nonneg (D.width_pos _ le_rfl).le (Finset.prod_nonneg fun i _ => sq_nonneg _)
  have hb : 0 ≤ B := (integral_nonneg (fun z => (hB z).1)).trans hM
  have cw : 0 ≤ widthConstant k gateSpeed windowLength B := by
    unfold widthConstant
    have ed : 0 < 1-exp (-(1/((2*k+1:ℕ):ℝ))*windowLength) :=
      sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by norm_num [windowLength])))
    unfold gateSpeed; positivity
  rw [show stripFactor k K B*D.widthMass^2=(K*delayWindowCost windowLength)*(widthConstant k gateSpeed windowLength B*D.widthMass)^2 by unfold stripFactor; ring]
  simp only [ENNReal.ofReal_mul (mul_nonneg hK hc),ENNReal.ofReal_mul hK,← ENNReal.ofReal_pow (mul_nonneg cw w)]
  exact le_rfl

/-- All three score residuals in terms of parameters of a single design.
The fixed coefficient of the early mass is independent of the bank calendar. -/
theorem all_cut_bound (D : ScoreDesign k S) {M H K X price a : ℝ} {m : ℕ} (hM : 0 ≤ M) (hH : 0 ≤ H)
    (ha : 0 < a) (ha' : a ≤ 1) (hm : 0 < m) (hs : D.smoothing = CubicExperiment.smoothing a m)
    (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1) (hK : 0 ≤ K) (hX : 1 ≤ X)
    (hl : ∀ p q, |D.bell p-D.bell q| ≤ K*|p-q|)
    (width : ∀ j ≤ k, 1/D.width j ≤ X) (vwidth : 1/D.velocityWidth ≤ X)
    (span : ∀ z, 0 ≤ z → |D.span z| ≤ exp (-z))
    (delay : ∀ z, 0 ≤ z → |D.delay z| ≤ exp (price-z))
    (hwin : ∀ u (l : Fin S) (q : ℝ),
      (∫⁻ x in (fun x : Times k => atLabel x.2 (2*k)) ⁻¹' Icc (q-windowLength) q,D.pairDensity u l x) ≤ ENNReal.ofReal M)
    (T : ℝ≥0) (x : Past 1 T) (v : Input 1) (t : ℝ≥0) :
    |exp (-a*t)*D.score (concat T x v) T+D.score v t-D.score (concat T x v) (T+t)| ≤
      3*(exp (-a*(m:ℝ)/16)*(S*M/(1-exp (-(a/2)*windowLength)))) +
      2*(⌈H/windowLength⌉₊ : ℕ)*(S*M) + 4*(S*tailConst k K X)*exp (price-H/4) := by
  apply D.score_cut ha.le (D.score_smoothing_error ha ha' (by norm_num [windowLength]) hM hm hs hwin)
    (fun T x v t => D.early_cut_mass (by norm_num [windowLength]) hM hwin T x v hH t.2)
  intro T x v t
  apply late_integral_bound (fun y : ℝ => D.rate (concat T x v) (T+y)-D.rate v y)
  · intro l r
    refine IntervalIntegrable.sub ?_ (D.rate_intervalIntegrable v l r)
    simpa [add_comm (T:ℝ)] using (D.rate_intervalIntegrable (concat T x v) (l+T) (r+T)).comp_add_right T
  · unfold tailConst oldConst recentConst markedChange gateChange crudeArm freeDecay; positivity
  · exact hH
  · exact D.late_rate T x v hK hX hB hl width vwidth span delay

/-- A score with this restart inequality has a continuous scalar encoder as
soon as a register expansion realizes it. The affine decoder runs the known
score on the incoming future from rest. -/
theorem scalar_message_of_expansion (D : ScoreDesign k S) {a err cost budget : ℝ}
    (ha : 0 ≤ a) (expansion : BPhysical.HasRegisterExpansion D.score err cost)
    (cut : ∀ T x v (t : ℝ≥0), |exp (-a*t)*D.score (concat T x v) T + D.score v t-D.score (concat T x v) (T+t)| ≤ budget) :
    ∃ (msg : (T : ℝ≥0) → Past 1 T → State 1) (dec : State 1 → Input 1 → ℝ≥0 → ℝ),
      (∀ T x (τ : ℝ), 0 < τ → ∃ κ : ℝ, 0 < κ ∧ ∀ y, pastDist x y < κ → dist (msg T x) (msg T y) < τ) ∧
      (∀ v t, ContinuousOn (fun q => dec q v t) (attainable msg)) ∧
      ∀ T x v t, |dec (msg T x) v t-D.score (concat T x v) (T+t)| ≤ budget+err := by
  obtain ⟨P,V,_,_,fit⟩ := expansion.realize
  obtain ⟨Z,hZ⟩ := ensemble_exact_online P
  let msg := fun T (x : Past 1 T) (_ : Fin 1) => Z.readout (Z.code T x)
  let dec := fun (q : State 1) (v : Input 1) (t : ℝ≥0) => exp (-a*t)*(V*q 0)+D.score v t
  refine ⟨msg,dec,?_,?_,?_⟩
  · intro T x τ hτ
    obtain ⟨ρ,hρ,h⟩ := Metric.continuousAt_iff.mp (Z.continuous_readout.continuousAt (x:=Z.code T x)) τ hτ
    obtain ⟨κ,hκ,h'⟩ := Z.code_continuous T x hρ
    refine ⟨κ,hκ,fun y hy => (dist_pi_lt_iff hτ).mpr fun _ => ?_⟩
    exact (dist_comm _ _).trans_lt (h ((dist_comm _ _).trans_lt (h' y hy)))
  · intro v t; exact ((continuous_const.mul (continuous_const.mul (continuous_apply (0:Fin 1)))).add continuous_const).continuousOn
  · intro T x v t
    let w := concat T x v
    have eqr : Z.readout (Z.code T x)=output P w T := by
      rw [← Z.afterCut_zero T x v]
      apply sub_eq_zero.mp
      simpa only [Predictor.afterCut,add_zero] using abs_nonpos_iff.mp (hZ w T)
    let A := exp (-a*t)
    have hA : A ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) t.2)
    have e : |A*(V*output P w T-D.score w T)| ≤ err := by
      rw [abs_mul,abs_of_pos (exp_pos _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) hA).trans (fit w T)
    change |A*(V*Z.readout (Z.code T x))+D.score v t-D.score w (T+t)| ≤ _
    rw [eqr,show A*(V*output P w T)+D.score v t-D.score w (T+t) =
      (A*D.score w T+D.score v t-D.score w (T+t))+A*(V*output P w T-D.score w T) by ring]
    exact (abs_add_le ..).trans (add_le_add (cut T x v t) e)

end PredictiveMemory.CubicExperiment.ScoreDesign
