import PredictiveMemory.BExperimentBankLoss

/-! Signed gain of the normalized score for the fixed packed bank, all
continuous sphere histories and their common observation time. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped NNReal BigOperators Topology
namespace PredictiveMemory.CubicExperiment.Packing
open ScoreDesign Calendar Calendar.Schedule Replay

theorem passes_eventually {P : ℝ} (hP : 8 ≤ P) :
    ∀ᶠ N : ℕ in atTop, 8 ≤ passes (delayCenter N) P ∧
      (passes (delayCenter N) P:ℝ)*P ≤ delayCenter N ∧
      delayCenter N/(8*P) ≤ passes (delayCenter N) P := by
  have p : 0 < P := by linarith
  have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop delayUnit_pos
  filter_upwards [h.eventually_ge_atTop (64*P)] with N hn
  change 64*P ≤ delayUnit*N at hn
  rw [← show delayCenter N=delayUnit*N from delayCenter_eq N] at hn
  have H : 0 ≤ delayCenter N := by linarith
  have lo := passes_lower p (by linarith only [hn,p] : 8*P ≤ delayCenter N)
  have upper : (passes (delayCenter N) P:ℝ) ≤ delayCenter N/(4*P) := Nat.floor_le (by positivity)
  have h8 : (8:ℝ) ≤ passes (delayCenter N) P := ((le_div_iff₀ (by positivity)).mpr (by linarith only [hn])).trans lo
  refine ⟨by exact_mod_cast h8,?_,lo⟩
  nlinarith only [(le_div_iff₀ (by positivity : 0 < 4*P)).mp upper,H]

def height (N : ℕ) : ℝ≥0 := ⟨delayCenter N, by rw [delayCenter_eq]; positivity [log_pos (by norm_num : (1:ℝ)<3/2)]⟩

theorem core_gain_eventually {a c : ℝ} (s : Scales a) (hc : 0 < c)
    (hrad : ∀ m, ∑ j ∈ Finset.range m, SpatialBell.radius c s.β₀ j ≤ 1/4)
    (accuracy : ℝ) {R : ℕ} (hR : 0 < R) (P : ℝ≥0) (hP : 8 ≤ (P:ℝ))
    (hnear : 2*leakUnit s.k c*(64/(P:ℝ)^4) ≤ diagonalUnit s.k/8) :
    ∀ᶠ N : ℕ in atTop, ∀ (hn : 1 < (N:ℝ)) (hs : 0 < count (2/100) (margin N) (width s N) s.k),
      let S := count (2/100) (margin N) (width s N) s.k
      let D := designAt s (-1/100) (2/100) c accuracy R N hn hs
      let H := height N
      let J := passes H P
      let B := designBank D J P H (margin N)
      ∀ ps : List (WriteSphere (J*S/4)), ps.length=R →
        (diagonalUnit s.k/2)*R*(J*S)*D.widthMass^2 ≤
          D.score (programInput (B.history true ps)) (R*(B.writeTime+B.readTime)) -
          D.score (programInput (B.history false ps)) (R*(B.writeTime+B.readTime)) := by
  filter_upwards [passes_eventually hP,diagonal_total_eventually s hc hrad accuracy hR,
     designAt_controls s hc accuracy (tailPower s) hR,designAt_lanes s c accuracy R,designAt_outer s c accuracy R,
     tail_loss_eventually s R,cross_loss_eventually s.k R c,rate_eventually hR] with N pass diag ctl lanes outer tail cross rate hn hs
  dsimp only
  intro ps hps
  let S := count (2/100) (margin N) (width s N) s.k
  let D := designAt s (-1/100) (2/100) c accuracy R N hn hs
  let H := height N
  let J := passes H P
  have hJ : 8 ≤ J := pass.1
  have cap : (J:ℝ)*P ≤ H := pass.2.1
  have pos : 0 < (H:ℝ) := zero_lt_one.trans_le rate.2.2
  have H4 : 4 ≤ J*S := by dsimp only [S]; nlinarith only [Nat.mul_le_mul hJ hs]
  have p4 : 4 < (P:ℝ) := by linarith
  let g : Schedule D J := ⟨P,H,margin N,(-1/100),(2/100),p4,cap,(outer hn hs).1,(outer hn hs).2⟩
  let t : ℝ≥0 := R*(3*H+J*P)
  have ht : (t:ℝ) ≤ 4*R*delayCenter N := by
    change ((R*(3*H+J*P):ℝ≥0):ℝ) ≤ 4*R*(H:ℝ)
    push_cast; nlinarith only [mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg R)]
  obtain ⟨kernel, budget⟩ := ctl hn hs
  have total := g.score_lower_from_diagonal ps (by omega) hP pos kernel (lanes hn hs).2.2 budget
    (fun z hz => by rw [abs_of_nonneg (kernel.smoothing z hz).1]; exact (kernel.smoothing z hz).2)
  dsimp only at total
  have timeeq : (ps.length:ℝ≥0)*(3*g.H+J*g.P)=t := by rw [hps]
  have costeq : offCost ps.length J g.P g.H (stripUnit s.k c*D.widthMass)=offCost R J P H (stripUnit s.k c*D.widthMass) := by rw [hps]
  rw [timeeq,costeq] at total
  have gain := diag hn hs J P H ps rfl p4 cap H4 hps
  have prime : (J:ℝ) ≤ H := (le_mul_of_one_le_right (Nat.cast_nonneg J) (by linarith : 1 ≤ (P:ℝ))).trans cap
  have w : D.widthMass=(N:ℝ)^(-widthCost s) := raw_width_mass s (by exact_mod_cast (zero_lt_one.trans hn))
  have loss := total_loss s.k S J R P H D.widthMass c (((t:ℝ)^(2*s.k+1))^2*rawTail s.k ((N:ℝ)^(-tailPower s)))
    hnear (cross J prime) (by rw [w]; linarith only [tail t ht]) (by exact_mod_cast Nat.mul_pos hR (by omega : 0 < J))
  let B := designBank D J P H (margin N)
  have dtime : R*(B.writeTime+B.readTime)=t := by
    change (R:ℝ≥0)*(H+(J*P+2*H))=R*(3*H+J*P); ring
  change _ ≤ D.score (programInput (B.history true ps)) (R*(B.writeTime+B.readTime)) -
    D.score (programInput (B.history false ps)) (R*(B.writeTime+B.readTime))
  rw [dtime]
  change (∑ b,∑ z,(diagonalMass D J P H B ps t true b z-diagonalMass D J P H B ps t false b z)) -
    2*S*(offCost R J P H (stripUnit s.k c*D.widthMass)+((t:ℝ)^(2*s.k+1))^2*rawTail s.k ((N:ℝ)^(-tailPower s))) ≤ _ at total
  change (3/200:ℝ)*R*(J*S)*(unitWeight s.k*D.widthMass^2) ≤
    ∑ b,∑ z,(diagonalMass D J P H B ps t true b z-diagonalMass D J P H B ps t false b z) at gain
  apply le_trans _ total
  change diagonalUnit s.k/2*R*(J*S)*D.widthMass^2 ≤ _
  unfold diagonalUnit at loss ⊢
  linarith only [gain,loss]

end PredictiveMemory.CubicExperiment.Packing
