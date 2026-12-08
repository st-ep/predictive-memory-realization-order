import PredictiveMemory.BUpperSlotCyclesClock
import PredictiveMemory.BUpperBankReadout

/-! A single speed bound on the complete, actual argument of the
permanent summary while its group runs. -/
noncomputable section
open Set Metric MeasureTheory Real
open scoped NNReal Topology
namespace PredictiveMemory.Cubic.Schedule.Grid
variable {B q D : ℕ} (G : Grid B)

def runningArguments (R : ℝ) (X : ℝ → State (registerCount q B D)) (j : Fin 3) (t : ℝ) : BankArguments q B D :=
  (fun c => G.duration j c t,clipRegister R (X t))

theorem group_argument_speed {K F R : ℝ}
    {mom : Clock q B D × State (registerCount q B D) → State D}
    {summary : Clock q B D × State (registerCount q B D) → State (registerCount q B D)}
    {u : Input 1} {init : State (registerCount q B D)} {X : ℝ → State (registerCount q B D)}
    (hx : G.RecorderPath K F R mom summary u init X) (hR : 1 ≤ R)
    (hm : ∀ t k, |mom (G.clockPhase K F t,clipRegister R (X t)) k| ≤ 1)
    (j : Fin 3) (k : ℕ) (g : Fin (2*B)) {a b : ℝ}
    (ha : G.groupStart j k g ≤ a) (hab : a ≤ b) (hb : b ≤ G.groupStart j k g+G.groupLength) :
    dist (groupArguments j g (G.runningArguments R X j b)) (groupArguments j g (G.runningArguments R X j a)) ≤
      max 1 (dataSpeed G.r R)*(b-a) := by
  let M := max 1 (dataSpeed G.r R)*(b-a)
  have hM : 0 ≤ M := mul_nonneg (zero_le_one.trans (le_max_left ..)) (sub_nonneg.mpr hab)
  have htM : b-a ≤ M := le_mul_of_one_le_left (sub_nonneg.mpr hab) (le_max_left ..)
  have hdM : dataSpeed G.r R*(b-a) ≤ M := mul_le_mul_of_nonneg_right (le_max_right ..) (sub_nonneg.mpr hab)
  have hgroup := G.group_times j k g
  apply (dist_pi_le_iff hM).mpr
  intro l
  let c := cell g l
  let d := detail g l
  simp only [groupArguments,Prod.dist_eq,max_le_iff]
  refine ⟨?_,?_,?_,?_⟩
  · change dist (G.duration j c b) (G.duration j c a) ≤ M
    change dist (G.duration j c b).val (G.duration j c a).val ≤ M
    rw [G.duration_eq j c k ⟨(hgroup.1.trans ha).trans hab,hb.trans hgroup.2⟩,
      G.duration_eq j c k ⟨hgroup.1.trans ha,(hab.trans hb).trans hgroup.2⟩]
    let o := G.start j k+(c:ℝ)*G.h
    have hshift : LipschitzWith 1 (fun t : ℝ => t-o) := by
      apply LipschitzWith.of_dist_le_mul; intro x y; simp [Real.dist_eq]
    have hl : LipschitzWith 1 (fun t : ℝ => max 0 (min (t-o) G.h)) :=
      (hshift.min_const G.h).const_max 0
    exact (by simpa [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hab)] using hl.dist_le_mul b a : _ ≤ b-a).trans htM
  · apply (dist_pi_le_iff hM).mpr; intro r
    simp only [coarseRegisterView,coarseValue]
    cases e : decodeAddress q r.val with
    | nil => simpa using hM
    | cons i w =>
      have hw := e ▸ decodeAddress_length q r.val
      simp only [dif_pos hw]
      exact (G.group_coarse_speed hx hR hm j k g c _ ha hab hb).trans hdM
  · apply (dist_pi_le_iff hM).mpr; intro m
    exact (G.group_detail_speed hx hR hm j k g l m _ ha hab hb).trans hdM
  · apply (dist_pi_le_iff hM).mpr; intro w
    apply (dist_pi_le_iff hM).mpr; intro m
    exact (G.group_detail_speed hx hR hm j k g l m w ha hab hb).trans hdM

end PredictiveMemory.Cubic.Schedule.Grid
