import PredictiveMemory.BUpperGroupMotion
import PredictiveMemory.BUpperEmptyCells

noncomputable section
open Real Metric Filter Set MeasureTheory
open scoped NNReal Topology
namespace PredictiveMemory.Cubic.Schedule.Grid

variable {n q B D : ℕ} (G : Grid B) {P : Ensemble n 1} {δ : ℝ} {T₀ : ℝ≥0} {a b : Past 1 T₀}
  (lib : ChordLibrary P δ a b) (φ : Fin D → Fin lib.N → ℝ) (T : CellTables q lib.N D)

theorem clockSummary_bound {R V ν K F : ℝ} (S : SummaryTracker (fun s => CellTables.groupSummary lib φ T B s) R V ν)
    (hR : 1 ≤ R) (hν : 0 ≤ ν) (p : Clock q B D) (x : State (registerCount q B D)) (i : Fin (registerCount q B D)) :
    |G.clockSummary K F lib φ T (p,clipRegister R x) i| ≤ S.bound := by
  unfold clockSummary; generalize registerAddress.symm i=z
  rcases z with h|(h|⟨⟨j,g,s⟩,d⟩)
  · simpa using S.bound_pos.le
  · simpa using S.bound_pos.le
  · have h := S.bounded s _ (G.arguments_ball K F hR j g p x) d; linarith only [h,hν]

theorem tracked_group {R ν F : ℝ} (hν : 0 < ν) (hR : 1 ≤ R) (hq : 0 < q)
    (S : SummaryTracker (fun s => CellTables.groupSummary lib φ T B s) R (max 1 (dataSpeed G.r R)) ν)
    (hw : 2*G.w ≤ S.width)
    {mom : Clock q B D × State (registerCount q B D) → State D} {u : Input 1}
    {z₀ : State (registerCount q B D)} {X : ℝ → State (registerCount q B D)}
    (hx : G.RecorderPath S.gain F R mom (G.clockSummary S.gain F lib φ T) u z₀ X)
    (hm : ∀ t d, |mom (G.clockPhase S.gain F t,clipRegister R (X t)) d| ≤ 1)
    (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (s : Bool) (d : Fin D)
    (small : |X (G.groupStart j k g) (registerAddress (.inr (.inr ((j,g,s),d))))| ≤ ν/32)
    (t : ℝ) (ht : t ∈ Icc (G.groupStart j k g) (G.groupStart j k g+G.groupLength)) :
    |X t (registerAddress (.inr (.inr ((j,g,s),d)))) -
      CellTables.groupSummary lib φ T B s (G.groupPath S.gain F R X j g t) d| ≤ ν/8 := by
  let a := G.groupStart j k g
  let b := a+G.groupLength
  let y := G.groupPath S.gain F R X j g
  let i : Fin (registerCount q B D) := registerAddress (.inr (.inr ((j,g,s),d)))
  let Y := fun v => CellTables.groupSummary lib φ T B v
  have gt := G.group_times j k g
  have a0 : 0 ≤ a := (G.start_nonneg j k).trans gt.1
  have ab : a ≤ b := le_add_of_nonneg_right G.groupLength_pos.le
  have v0 : 0 ≤ max 1 (dataSpeed G.r R) := zero_le_one.trans (le_max_left ..)
  have speed (t) (ht : t ∈ Icc a b) (s) (hs : s ∈ Icc a b) :
      dist (y t) (y s) ≤ max 1 (dataSpeed G.r R)*|t-s| := G.groupPath_speed hx hR hm j k g ht hs
  have lip : LipschitzOnWith ⟨_,v0⟩ y (Icc a b) := LipschitzOnWith.of_dist_le_mul speed
  have reg : ContinuousOn (fun t => Y s (y t) d) (Icc a b) :=
    ((continuous_apply d).comp (CellTables.groupSummary_regular lib φ T B s).continuous).comp_continuousOn lip.continuousOn
  have hstart (l : Fin B) : (y a l).1=0 := by
    change G.clockDuration S.gain F j (cell g l) (G.clockPhase (q:=q) (D:=D) S.gain F a)=0
    rw [G.clockDuration_time]; apply Subtype.ext
    rw [G.duration_eq j (cell g l) k ⟨gt.1,ab.trans gt.2⟩]
    have off := (G.cellInGroup l).1
    have eqn := G.relativeCell j k g l
    change G.cellStart j k g l=_ at eqn
    change max 0 (min (a-(G.start j k+(cell g l:ℕ)*G.h)) G.h)=0
    rw [max_eq_left]; apply (min_le_left ..).trans; rw [sub_nonpos,←eqn]
    change a ≤ a+(l:ℝ)*G.h; exact le_add_of_nonneg_right off
  have zero := congrFun (CellTables.groupSummary_zero lib φ T hq (y a) hstart s) d
  apply S.track hν v0 ab y (fun t _ => G.arguments_ball S.gain F hR j g _ _) speed s d reg
    (G.permanent j g) (fun t => X t i) (G.permanent_regular j g).continuous (fun u _ => (G.permanent_bounds j g u).1)
    (fun t ht hlo => G.permanent_recent_mass j k g hw hlo ht.2) _ _ t ht
  · intro c e ac ce eb
    have c0 := a0.trans ac
    have e0 := c0.trans ce
    have sol := onCell_coord i (Upper.onCell_of_path (hx ⟨e,e0⟩) c0 ce (le_refl (e:ℝ)))
    apply sol.congr_field ce
    intro v hv
    have hid := G.idle_active j k ⟨(gt.1.trans ac).trans hv.1,(hv.2.trans eb).trans gt.2⟩
    change G.clockGate S.gain F (G.clockPhase S.gain F v) i * signedLetter (registerLetter (registerAddress.symm i)) _ * _ -
      G.clockDecay S.gain F (G.clockPhase S.gain F v) i*X v i=_
    simp only [i,G.clockGate_time,G.clockDecay_time,Equiv.symm_apply_apply,gateSignal,decaySignal,ClockSignal.mulConst,ClockSignal.add,
      registerLetter,signedLetter,if_true,mul_one,registerSource,RegisterSource.eval,G.clockSummary_read,hid,mul_zero,add_zero]
    dsimp only [y,groupPath]; ring
  · change |X a i-CellTables.groupSummary lib φ T B s (y a) d| ≤ ν/32
    rw [zero,Pi.zero_apply,sub_zero]; exact small

end PredictiveMemory.Cubic.Schedule.Grid
