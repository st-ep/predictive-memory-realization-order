import PredictiveMemory.BUpperTrackedGroup
import PredictiveMemory.BUpperSnapshots

noncomputable section
open Real Set Filter Metric
open scoped NNReal
namespace PredictiveMemory.Cubic.Schedule.Grid
variable {n q B D : ℕ} (G : Grid B)

theorem snapshot_summary {P : Ensemble n 1} {δ : ℝ} {T₀ : ℝ≥0} {a b : Past 1 T₀} (lib : ChordLibrary P δ a b)
    (φ : Fin D → Fin lib.N → ℝ) (T : CellTables q lib.N D)
    {R ν F : ℝ} (hν : 0 < ν) (hR : 1 ≤ R) (hF : 0 ≤ F) (hq : 0 < q)
    (S : SummaryTracker (fun s => CellTables.groupSummary lib φ T B s) R (max 1 (dataSpeed G.r R)) ν)
    (hw : 2*G.w ≤ S.width)
    {mom : Clock q B D × State (registerCount q B D) → State D} {u : Input 1} {v : State D}
    {X : ℝ → State (registerCount q B D)}
    (hx : G.RecorderPath S.gain F R mom (G.clockSummary S.gain F lib φ T) u (initialRegisters v) X)
    (hm : ∀ t d, |mom (G.clockPhase S.gain F t,clipRegister R (X t)) d| ≤ 1)
    (reset : ∀ i t, 0 ≤ t → exp (-F)*|X t i| ≤ ν/32)
    (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (s : Bool) {t : ℝ} (ht : t ∈ Icc (G.start j k) (G.start j k+2*G.H))
    (bounded : ∀ d, |CellTables.groupSummary lib φ T B s (G.groupPath S.gain F R X j g (G.snapshotTime j k g t)) d| ≤ R) :
    dist (summaryVector j g s (G.runningArguments R X j t))
      (CellTables.groupSummary lib φ T B s (G.groupPath S.gain F R X j g (G.snapshotTime j k g t))) ≤ ν := by
  let a := G.groupStart j k g
  let b := a+G.groupLength
  let y := G.groupPath S.gain F R X j g
  let Y := CellTables.groupSummary lib φ T B s
  have gt := G.group_times j k g
  have ab : a ≤ b := le_add_of_nonneg_right G.groupLength_pos.le
  have t0 := (G.start_nonneg j k).trans ht.1
  apply (dist_pi_le_iff hν.le).mpr; intro d
  let addr : Fin (registerCount q B D) := registerAddress (.inr (.inr ((j,g,s),d)))
  have entry : |X a addr| ≤ ν/32 :=
    G.permanent_entry hx (by positivity) S.gain_pos.le hF reset j k g s d
  have obs : |X t addr-Y (y (G.snapshotTime j k g t)) d| ≤ ν/8 := by
    by_cases early : t ≤ a
    · have hold : X a addr=X t addr := by
        apply G.held_row hx t0 early
        intro z hz
        have off := (G.permanent_timing j g).early k z (ht.1.trans hz.1) hz.2
        have idle := G.idle_active j k ⟨ht.1.trans hz.1,hz.2.trans (ab.trans gt.2)⟩
        change S.gain*G.permanent j g z=0 ∧ S.gain*G.permanent j g z+F*G.idle j z=0
        simp [off,idle]
      have ys (l : Fin B) : (y t l).1=0 := by
        change G.clockDuration S.gain F j (cell g l) (G.clockPhase (q:=q) (D:=D) S.gain F t)=0
        rw [G.clockDuration_time]; apply Subtype.ext
        rw [G.duration_eq j (cell g l) k ht]
        change max 0 (min (t-(G.start j k+(cell g l:ℕ)*G.h)) G.h)=0
        rw [max_eq_left]; apply (min_le_left ..).trans
        rw [sub_nonpos,←G.relativeCell]; exact early.trans (le_add_of_nonneg_right (G.cellInGroup l).1)
      have zero := congrFun (CellTables.groupSummary_zero lib φ T hq (y t) ys s) d
      change |X t addr-Y (y (min t b)) d| ≤ _
      rw [min_eq_left (early.trans ab),←hold]; change |X a addr-CellTables.groupSummary lib φ T B s (y t) d| ≤ _
      rw [zero,Pi.zero_apply,sub_zero]; linarith only [entry,hν]
    · have aτ : a ≤ min t b := le_min (le_of_not_ge early) ab
      have h := G.tracked_group lib φ T hν hR hq S hw hx hm j k g s d entry (min t b) ⟨aτ,min_le_right ..⟩
      by_cases late : b ≤ t
      · have eqn := G.permanent_frozen hx j k g s d late ht.2
        change |X t addr-Y (y (min t b)) d| ≤ _
        rw [show X t addr=X b addr from eqn,min_eq_right late]
        simpa only [min_eq_right late] using h
      · change |X t addr-Y (y (min t b)) d| ≤ _
        rw [min_eq_left (le_of_not_ge late)]
        simpa only [min_eq_left (le_of_not_ge late)] using h
  have bd := abs_le.mp (bounded d)
  let z := Y (y (G.snapshotTime j k g t)) d
  have fix : scalarClip R z=z := by
    unfold scalarClip; rw [min_eq_left bd.2,max_eq_left bd.1]
  have nonexp := (scalarClip_lip R).dist_le_mul (X t addr) z
  rw [fix,NNReal.coe_one,one_mul] at nonexp
  exact nonexp.trans (obs.trans (by linarith only [hν]))

end PredictiveMemory.Cubic.Schedule.Grid
