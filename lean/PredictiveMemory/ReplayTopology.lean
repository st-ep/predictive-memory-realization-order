import PredictiveMemory.Model
import PredictiveMemory.Writes
import BasicResults.BorsukUlam

noncomputable section
open Set Metric
namespace PredictiveMemory.Replay

/-- Apply Borsuk–Ulam to the odd difference of an endpoint map. The map can
be extended arbitrarily off the sphere because continuity is needed only on it. -/
theorem antipodal_endpoint {d r : ℕ} (hr : r < d)
    (F : WriteSphere d → State r) (hF : Continuous F) : ∃ p, F p = F (-p) := by
  classical
  let S := sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  let G (x : EuclideanSpace ℝ (Fin d)) := if hx : x ∈ S then F ⟨x,hx⟩ else 0
  have hc : ContinuousOn G S := by
    rw [continuousOn_iff_continuous_restrict]
    simpa [Set.restrict,G] using hF
  have hm : MapsTo (fun x => -x) S S := fun _ hx => by simpa [S] using hx
  have hodd : Function.Odd (fun x => G x - G (-x)) := by intro x; simp
  obtain ⟨x,hx,hzero⟩ := borsukUlam hr _ (hc.sub (hc.comp continuous_neg.continuousOn hm)) hodd
  have hxS : x ∈ S := hx
  refine ⟨⟨x,hx⟩, ?_⟩
  change F ⟨x,hxS⟩ = F ⟨-x,hm hxS⟩
  simpa only [G,Function.comp_apply,dif_pos hxS,dif_pos (hm hxS)] using sub_eq_zero.mp hzero

end PredictiveMemory.Replay
