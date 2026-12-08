import PredictiveMemory.BExperimentBankCubic

/-! The bank count can be chosen after the period to exceed any prescribed
multiple of the all-cut mass H S U². Both choices precede the scale,
history and online simulator. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped NNReal BigOperators Topology
namespace PredictiveMemory.CubicExperiment.Packing
open ScoreDesign Calendar Calendar.Schedule Replay

theorem bank_gain_above {a c : ℝ} (s : Scales a) (hc : 0 < c)
    (hrad : ∀ m, ∑ j ∈ Finset.range m, SpatialBell.radius c s.β₀ j ≤ 1/4) (target : ℝ) :
    ∃ P : ℝ≥0, 8 ≤ (P:ℝ) ∧ ∃ R : ℕ, 0 < R ∧ ∀ accuracy : ℝ,
      ∀ᶠ N : ℕ in atTop, ∀ (hn : 1 < (N:ℝ)) (hs : 0 < count (2/100) (margin N) (width s N) s.k),
      let S := count (2/100) (margin N) (width s N) s.k
      let D := designAt s (-1/100) (2/100) c accuracy R N hn hs
      let H := height N
      let J := passes H P
      let B := designBank D J P H (margin N)
      ∃ gain : ℝ, target*(delayCenter N*S*D.widthMass^2)<gain ∧
        ∀ ps : List (WriteSphere (J*S/4)), ps.length=R →
          gain ≤ D.score (programInput (B.history true ps)) (R*(B.writeTime+B.readTime)) -
            D.score (programInput (B.history false ps)) (R*(B.writeTime+B.readTime)) := by
  obtain ⟨P,p8,near⟩ := exists_period s.k c
  have p0 : 0 < (P:ℝ) := by linarith
  let d := diagonalUnit s.k
  have d0 : 0 < d := diagonalUnit_pos _
  obtain ⟨R,hR⟩ := exists_nat_gt (max (16*(P:ℝ)*target/d) 1)
  have r0 : 0 < R := by
    have : (1:ℝ) < R := (le_max_right ..).trans_lt hR
    exact_mod_cast (zero_lt_one.trans this)
  have big : 16*(P:ℝ)*target < R*d := (div_lt_iff₀ d0).mp ((le_max_left ..).trans_lt hR)
  refine ⟨P,p8,R,r0,fun accuracy => ?_⟩
  filter_upwards [passes_eventually p8,core_gain_eventually s hc hrad accuracy r0 P p8 near,rate_eventually r0] with N pass win rate hn hs
  let S := count (2/100) (margin N) (width s N) s.k
  let D := designAt s (-1/100) (2/100) c accuracy R N hn hs
  let H := delayCenter N
  let J := passes H P
  have hp : 0 < H := zero_lt_one.trans_le rate.2.2
  have u : D.widthMass=(N:ℝ)^(-widthCost s) := raw_width_mass s (by exact_mod_cast (zero_lt_one.trans hn))
  have u0 : 0 < D.widthMass := u ▸ rpow_pos_of_pos (zero_lt_one.trans hn) _
  have a1 : target*H < (R:ℝ)*d/(16*P)*H := mul_lt_mul_of_pos_right
    ((lt_div_iff₀ (by positivity : 0 < 16*(P:ℝ))).mpr (by linarith only [big])) hp
  have a2 := mul_le_mul_of_nonneg_left (pass.2.2) (show 0 ≤ d/2*(R:ℝ) by positivity)
  have a3 : target*H < d/2*R*(J:ℝ) := a1.trans_le ((le_of_eq (by ring)).trans a2)
  have a4 := mul_lt_mul_of_pos_right a3 (mul_pos (show 0 < (S:ℝ) by exact_mod_cast hs) (sq_pos_of_pos u0))
  refine ⟨d/2*R*(J*S)*D.widthMass^2, ?_,win hn hs⟩
  change target*(H*S*D.widthMass^2) < _
  calc _ = target*H*(S*D.widthMass^2) := by ring
       _ < d/2*R*J*(S*D.widthMass^2) := a4
       _ = _ := by ring

end PredictiveMemory.CubicExperiment.Packing
