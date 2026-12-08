import PredictiveMemory.BUpperObservedCell
import PredictiveMemory.BUpperScheduleAccuracy
import PredictiveMemory.BUpperSlotCyclesUse
import PredictiveMemory.BUpperGroupMotion

/-! A completed group is read at its last instant before the detail slots
are reused. Coarse rows remain in their original permanent cells. -/
noncomputable section
open Real Set Metric MeasureTheory
open scoped NNReal Topology
namespace PredictiveMemory.Cubic.Schedule.Grid
variable {B D q : ℕ} (G : Grid B)

def snapshotTime (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (t : ℝ) := min t (G.groupStart j k g+G.groupLength)

theorem snapshot_duration (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (l : Fin B) {t : ℝ}
    (ht : t ∈ Icc (G.start j k) (G.start j k+2*G.H)) :
    G.duration j (cell g l) (G.snapshotTime j k g t)=G.duration j (cell g l) t := by
  by_cases he : t ≤ G.groupStart j k g+G.groupLength
  · simp [snapshotTime,min_eq_left he]
  have hg := G.group_times j k g
  have hcell := (G.cell_times j k g l).2
  rw [snapshotTime,min_eq_right (le_of_not_ge he)]
  apply Subtype.ext
  rw [G.duration_eq j _ k ⟨by linarith only [hg.1,G.groupLength_pos],hg.2⟩,G.duration_eq j _ k ht,←G.relativeCell]
  simp only [min_eq_right (by linarith only [hcell]: G.h ≤ G.groupStart j k g+G.groupLength-G.cellStart j k g l),
    min_eq_right (by linarith only [hcell,he]: G.h ≤ t-G.cellStart j k g l)]

theorem snapshot_window (j : Fin 3) (k : ℕ) (g : Fin (2*B)) {t : ℝ} (ht : t ∈ Icc (G.start j k) (G.start j k+2*G.H)) :
    G.snapshotTime j k g t ∈ Icc (G.start j k) (G.start j k+2*G.H) := by
  have h := (G.group_times j k g).1
  exact ⟨le_min ht.1 (by linarith only [h,G.groupLength_pos]),(min_le_left ..).trans ht.2⟩

theorem positive_snapshot (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (i : Fin B) (t : ℝ≥0)
    (ht : (t:ℝ) ∈ Icc (G.start j k) (G.start j k+2*G.H)) (hd : 0 < (G.duration j (cell g i) t:ℝ)) :
    (G.cut j k t (cell g i) : ℝ) = G.cellStart j k g i ∧ G.cellStart j k g i < G.snapshotTime j k g t ∧
    (G.duration j (cell g i) t:ℝ)=min (G.snapshotTime j k g t-G.cellStart j k g i) G.h := by
  have he := G.duration_eq j (cell g i) k (G.snapshot_window j k g ht)
  rw [G.snapshot_duration j k g i ht,←G.relativeCell] at he
  have hm : 0 < min (G.snapshotTime j k g t-G.cellStart j k g i) G.h := by
    rw [he] at hd; exact (lt_max_iff.mp hd).resolve_left (lt_irrefl _)
  have hs := sub_pos.mp ((lt_min_iff.mp hm).1)
  exact ⟨by change min (t:ℝ) _ = _; rw [←G.relativeCell,min_eq_right (hs.le.trans (min_le_left ..))],hs,he.trans (max_eq_right hm.le)⟩

theorem duration_upper (j : Fin 3) (i : Fin (2*B^2)) (t : ℝ) : (G.duration j i t:ℝ) ≤ G.h :=
  mul_le_of_le_one_right G.h_pos.le (Upper.gateTrain_bounds ..).2

theorem cut_stop (j : Fin 3) (k : ℕ) (t : ℝ≥0) (ht : (t:ℝ) ∈ Icc (G.start j k) (G.start j k+2*G.H)) (i : Fin (2*B^2)) :
    G.cut j k t i + durationNN (G.duration j i t) ≤ t := by
  change (G.cut j k t i:ℝ)+(G.duration j i t:ℝ) ≤ (t:ℝ)
  rw [G.cut_duration j k t ht i]
  linarith only [show (G.cut j k t (i.val+1):ℝ) ≤ t from min_le_left ..]

theorem snapshot_mix_actual {n : ℕ} {P : Ensemble n 1} {δ h W σ : ℝ} {T : ℝ≥0} {a b : Past 1 T}
    {lib : ChordLibrary P δ a b} {feat : WindowFeatures lib D} {bank : PulseBank}
    (S : WindowTables (B:=B) (q:=q) feat bank h W σ) {K F R : ℝ}
    {mom : Clock q B D × State (registerCount q B D) → State D}
    {summary : Clock q B D × State (registerCount q B D) → State (registerCount q B D)}
    {u : Input 1} {v : State D} {X : ℝ → State (registerCount q B D)}
    (hx : G.RecorderPath K F R mom summary u (initialRegisters v) X)
    (j : Fin 3) (k : ℕ) (t : ℝ≥0) (ht : (t:ℝ) ∈ Icc (G.start j k) (G.start j k+2*G.H)) (g : Fin (2*B)) (l : Fin B) :
    S.cellMix l (G.groupPath K F R X j g (G.snapshotTime j k g t))=(S.laws.bankProgram j g l).eval (G.runningArguments R X j t) := by
  apply S.snapshot_mix
  · change G.clockDuration K F _ _ (G.clockPhase K F _)=_
    rw [G.clockDuration_time];exact G.snapshot_duration j k g l ht
  · change coarseRegisterView _ (clipRegister R (X _))=coarseRegisterView _ (clipRegister R (X t))
    by_cases h : (t:ℝ) ≤ G.groupStart j k g+G.groupLength
    · rw [snapshotTime,min_eq_left h]
    rw [snapshotTime,min_eq_right (le_of_not_ge h)]
    have hf (w) := G.coarse_frozen hx j k g l w (G.cell_times j k g l).2 (G.group_times j k g).2
    have hf' (w) := G.coarse_frozen hx j k g l w ((G.cell_times j k g l).2.trans (le_of_not_ge h)) ht.2
    funext z
    simp only [coarseRegisterView,coarseValue]
    split <;> try rfl
    split <;> try rfl
    change scalarClip R _ = scalarClip R _
    rw [hf,hf']

end PredictiveMemory.Cubic.Schedule.Grid
