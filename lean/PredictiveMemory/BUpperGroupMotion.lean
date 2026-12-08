import PredictiveMemory.BUpperSummaryModulus
import PredictiveMemory.BUpperSlotCyclesSpeed

noncomputable section
open Real Filter Set Metric 
open scoped NNReal Topology
namespace PredictiveMemory.Cubic.Schedule.Grid

variable {B q D : ℕ} (G : Grid B)

theorem arguments_ball (K F : ℝ) {R : ℝ} (hR : 1 ≤ R) (j : Fin 3) (g : Fin (2*B))
    (p : Clock q B D) (x : State (registerCount q B D)) :
    G.arguments K F j g (p,clipRegister R x) ∈ closedBall (0:GroupArguments B q D) R := by
  have r0 := zero_le_one.trans hR
  have c (i) : dist (clipRegister R x i) 0 ≤ R := by
    rw [dist_zero_right]
    exact (norm_le_pi_norm _ _).trans (clipRegister_bound r0 x)
  rw [mem_closedBall]
  apply (dist_pi_le_iff r0).mpr; intro l
  change max (dist (G.clockDuration K F j (cell g l) p) (0:unitInterval)) _ ≤ R
  refine max_le ?_ ?_
  · let d := G.clockDuration K F j (cell g l) p
    change |(d:ℝ)-0| ≤ R; rw [sub_zero,abs_of_nonneg d.property.1]; exact d.property.2.trans hR
  · apply max_le
    · apply (dist_pi_le_iff r0).mpr; intro w
      change |coarseValue (j,cell g l) (clipRegister R x) (decodeAddress q w.val)-0| ≤ R
      rw [sub_zero]
      cases decodeAddress q w.val with
      | nil => simpa [coarseValue] using hR
      | cons i v => dsimp only [coarseValue]; split_ifs
                    · exact (norm_le_pi_norm _ _).trans (clipRegister_bound r0 x)
                    · simpa using r0
    · exact max_le ((dist_pi_le_iff r0).mpr fun _ => c _) ((dist_pi_le_iff r0).mpr fun _ => (dist_pi_le_iff r0).mpr fun _ => c _)

variable {K F R : ℝ} {mom : Clock q B D × State (registerCount q B D) → State D}
  {summary : Clock q B D × State (registerCount q B D) → State (registerCount q B D)}
  {u : Input 1} {z₀ : State (registerCount q B D)} {X : ℝ → State (registerCount q B D)}

def groupPath (G : Grid B) (K F R : ℝ) (X : ℝ → State (registerCount q B D)) (j : Fin 3) (g : Fin (2*B))
    (t : ℝ) : GroupArguments B q D := G.arguments K F j g (G.clockPhase K F t,clipRegister R (X t))

theorem groupPath_speed (hx : G.RecorderPath K F R mom summary u z₀ X) (hR : 1 ≤ R)
    (hm : ∀ t i, |mom (G.clockPhase K F t,clipRegister R (X t)) i| ≤ 1)
    (j : Fin 3) (k : ℕ) (g : Fin (2*B)) {a b : ℝ} (ha : a ∈ Icc (G.groupStart j k g) (G.groupStart j k g+G.groupLength))
    (hb : b ∈ Icc (G.groupStart j k g) (G.groupStart j k g+G.groupLength)) :
    dist (G.groupPath K F R X j g a) (G.groupPath K F R X j g b) ≤ max 1 (dataSpeed G.r R)*|a-b| := by
  have eval (t) : G.groupPath K F R X j g t=groupArguments j g (G.runningArguments R X j t) := by
    unfold groupPath arguments runningArguments
    simp only [G.clockDuration_time]
  rw [eval,eval]
  rcases le_total a b with ab|ba
  · rw [dist_comm,abs_of_nonpos (sub_nonpos.mpr ab),neg_sub]
    exact G.group_argument_speed hx hR hm j k g ha.1 ab hb.2
  · rw [abs_of_nonneg (sub_nonneg.mpr ba)]
    exact G.group_argument_speed hx hR hm j k g hb.1 ba ha.2

end PredictiveMemory.Cubic.Schedule.Grid
