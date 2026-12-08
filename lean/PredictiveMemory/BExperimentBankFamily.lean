import PredictiveMemory.BExperimentBankExpansion
import PredictiveMemory.BExperimentBankMeasured
import PredictiveMemory.CubicAllCuts

/-! The entire lower family from the physical approximation of the concrete
score. Widths, period, bank count and dimension are fixed before choosing the
accuracy of that approximation or quantifying over simulators. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped NNReal BigOperators Topology
namespace PredictiveMemory.CubicExperiment.Packing
open ScoreDesign Calendar Replay

theorem scoreFamily_of_packedPhysicalExpansion (physical : PackedPhysicalExpansion) : ScoreFamily := by
  intro a _ ha
  obtain ⟨s⟩ := exists_scales ha
  have β : 0 < s.β₀ := (by linarith only [le_max_right (max s.e s.dStar) (1/2:ℝ),s.tails.1])
  obtain ⟨c,hc,hrad⟩ := SpatialBell.exists_small_radius β s.tails.2.1
  let hand := handConstant s.k (SpatialBell.area c) + 1
  have hnhand : 0 ≤ hand := by dsimp only [hand]; linarith only [handConstant_nonneg s.k (SpatialBell.area c)]
  obtain ⟨P,hP,R,hR,hgain⟩ := bank_gain_above s hc hrad (512*(hand+1))
  have hp : 0 < (P:ℝ) := by linarith
  let B := 2*widthCost s+1
  have bpos : 0 < B := by dsimp only [B]; linarith only [widthCost_nonneg s]
  obtain ⟨accuracy,C,hC,expansion⟩ := physical s c hc hrad R hR B bpos
  let root := (2/100:ℝ)
  let A := delayUnit/(64*P)*(root/(80^(s.k+1)*2^s.k))
  refine ⟨1+s.widthExponent s.k,((4*(s.k+1):ℕ):ℝ),A,C,B,s.exponent,by positivity,
    by dsimp only [A,root]; positivity [delayUnit_pos],hC,bpos.le,?_⟩
  filter_upwards [expansion,hgain accuracy,designAt_all_cuts s (-1/100) root c accuracy hc hrad hR,
    dimension_eventually s (by norm_num : 0 < root) delayUnit_pos hp,leaves_eventually s (by norm_num : 0 < root),
    rate_eventually hR,eventually_ge_atTop 2] with N expand gain cut dimension leaves rate n₂
  have hn : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have n0 := zero_lt_one.trans hn
  have lg : 0 < log (N:ℝ) := log_pos hn
  let S := count root (margin N) (width s N) s.k
  have hs : 0 < S := by
    have : (0:ℝ) < S := (show 0 < root/(80^(s.k+1)*2^s.k)*(N:ℝ)^(s.widthExponent s.k)/(log (N:ℝ))^(4*(s.k+1)) by
        dsimp only [root]; positivity).trans_le leaves
    exact_mod_cast this
  let D := designAt s (-1/100) root c accuracy R N hn hs
  let U := D.widthMass
  let m := delayCenter N*S*U^2
  let J := passes (height N) P
  have m0 : 0 < m := by
    have ue : U=(N:ℝ)^(-widthCost s) := raw_width_mass s (by exact_mod_cast n0)
    have u : 0 < U := by rw [ue]; exact rpow_pos_of_pos n0 _
    dsimp only [m]; positivity [show 0 < delayCenter N from zero_lt_one.trans_le rate.2.2]
  have em : (N:ℝ)^(-B) ≤ m :=
    (Real.rpow_le_rpow_of_exponent_le hn.le (by dsimp only [B]; linarith : -B ≤ -(2*widthCost s))).trans
    (mass_digit_cost s (by exact_mod_cast n0) hs rate.2.2)
  have hd : A*(N:ℝ)^(1+s.widthExponent s.k)/(log (N:ℝ))^((4*(s.k+1):ℕ):ℝ) ≤ ((J*S/4:ℕ):ℝ) := by
    rw [Real.rpow_natCast]
    simpa only [A,J,S,height,delayCenter_eq,delayUnit,NNReal.coe_mk] using dimension
  have expn := expand hn hs
  obtain ⟨msg,dec,hmsg,hdec,handed⟩ := D.scalar_message_of_expansion rate.1.le expn (cut hn hs)
  obtain ⟨g,gbig,gained⟩ := gain hn hs
  let bank := designBank D J P (height N) (margin N)
  refine ⟨s.k,S,J*S/4,D,m,(N:ℝ)^(-B),m0,em,em,hd,⟨{
    hand := hand, hand_nonneg := hnhand, message := msg, predict := dec,
    message_continuous := hmsg, predict_continuous := hdec, handoff := ?_,
    bank := bank, repetitions := R, gain := g, gain_large := gbig,
    gain_bound := gained, expansion := expn }⟩⟩
  intro T x v t
  apply (handed T x v t).trans
  change handConstant s.k (SpatialBell.area c)*m+(N:ℝ)^(-B) ≤ hand*m
  dsimp only [hand]; linarith only [em]

theorem cubicLower_of_packedPhysicalExpansion (physical : PackedPhysicalExpansion) : CubicLower :=
  cubicLower_of_indexedExperiments (indexedExperiments_of_physicalFamily
    (physicalFamily_of_scoreFamily (scoreFamily_of_packedPhysicalExpansion physical)))

end PredictiveMemory.CubicExperiment.Packing
