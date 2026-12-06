import PredictiveMemory.ReplayTopology
import PredictiveMemory.Consequences

/-! The fixed cut and experimenter's pasts precede the encoder. A different
shared continuation and a different elapsed time can test each antipodal pair. -/
noncomputable section
open Set Metric
open scoped NNReal Topology
namespace PredictiveMemory

structure ObservableSphere {n m : ℕ} (P : Ensemble n m) (N : ℕ) (gain : ℝ) where
  cut : ℝ≥0
  past : Replay.WriteSphere N → Past m cut
  continuous_past : ∀ p η, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ q,
    dist q p < δ → pastDist (past p) (past q) < η
  read_pair : ∀ p, ∃ (v : Input m) (t : ℝ≥0),
    2 * gain ≤ |cutOutput P cut (past p) v t - cutOutput P cut (past (-p)) v t|

theorem ObservableSphere.order_lower {n m N : ℕ} {P : Ensemble n m} {gain ε : ℝ}
    (S : ObservableSphere P N gain) (hε : ε < gain) : (N : ENat) ≤ staticOrder P ε := by
  apply le_sInf
  rintro _ ⟨s, ⟨E,D,hE,_,he⟩,rfl⟩
  apply ENat.coe_le_coe.mpr
  by_contra! hs
  have hc : Continuous (fun p => E S.cut (S.past p)) := by
    rw [Metric.continuous_iff]
    intro p η hη
    obtain ⟨δ,hδ,hcode⟩ := hE S.cut (S.past p) η hη
    obtain ⟨ρ,hρ,hpast⟩ := S.continuous_past p δ hδ
    refine ⟨ρ,hρ,fun q hq => ?_⟩
    rw [dist_comm]
    exact hcode (S.past q) (hpast q hq)
  obtain ⟨p,hp⟩ := Replay.antipodal_endpoint hs _ hc
  obtain ⟨v,t,hgap⟩ := S.read_pair p
  have h₁ := abs_le.mp (he S.cut (S.past p) v t)
  have h₂ := abs_le.mp (he S.cut (S.past (-p)) v t)
  change E S.cut (S.past p) = E S.cut (S.past (-p)) at hp
  rw [hp] at h₁
  have hdiam : |cutOutput P S.cut (S.past p) v t - cutOutput P S.cut (S.past (-p)) v t| ≤ 2 * ε :=
    abs_le.mpr ⟨by linarith [h₁.2,h₂.1], by linarith [h₁.1,h₂.2]⟩
  linarith

end PredictiveMemory
