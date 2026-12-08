import PredictiveMemory.BExperimentBankRuns

/-! Every ordered core of a physically executed write or read has the gate
calibration in the score's definition. All accesses to a parent marker or
bridge use exactly the same event time. -/
noncomputable section
open Real Set MeasureTheory
open scoped NNReal BigOperators
namespace PredictiveMemory.CubicExperiment.Calendar
open PreparedPath Replay ScoreDesign
variable {k S : ℕ}

private theorem event_marker (D : ScoreDesign k S) (l : Fin S) {j : ℕ} (hj : j < k)
    {q : Fin (2*k+1)} (hq : q.val=2*j) : D.eventCenter l q = D.marker l j := by
  have h : q.val/2=j := by omega
  rw [eventCenter,h]
  simp [ScoreDesign.center,hj.ne,hq]

private theorem event_bridge (D : ScoreDesign k S) (l : Fin S) {j : ℕ} (hj : j < k)
    {q : Fin (2*k+1)} (hq : q.val=2*j+1) : D.eventCenter l q = D.bridge l j := by
  have h : q.val/2=j := by omega
  rw [eventCenter,h]
  simp [ScoreDesign.center,hj.ne,hq]

private theorem event_terminal (D : ScoreDesign k S) (l : Fin S) {q : Fin (2*k+1)}
    (hq : q.val=2*k) : D.eventCenter l q=D.daughter l k := by simp [eventCenter,hq,ScoreDesign.center]

/-- Pointwise calibration of the prescribed true physical path on every
label's core clock box. This also proves that all of these clock times are in
the moving, positive-velocity part of their respective pass. -/
theorem LaneSettings.core_sample {D : ScoreDesign k S} {T lo root lane : ℝ} (s : LaneSettings D T lo root lane)
    (l : Fin S) (v : Fin S → ℝ) (hv : ∀ i, |v i| ≤ 1) {q : Fin (2*k+1)} {t : ℝ}
    (hx : |chart lane t-D.eventCenter l q| ≤ D.width (q.val/2)/32) :
    let p := localPass D T lane v
    t ∈ Icc (0:ℝ) 4 ∧ |p.displacement t-D.eventCenter l q| ≤ D.width (q.val/2)/4 ∧
      |p.speed t/2-lane| ≤ D.velocityWidth ∧
      (∀ j : Fin k, q.val=2*j.val → p.displacement t+p.speed t/2=D.marker l j+lane) ∧
      (∀ j : Fin k, q.val=2*j.val+1 → p.speed t/2=lane) ∧
      (q.val=2*k → p.acceleration t=v l/10) := by
  let p := localPass D T lane v
  have hb (h : chart lane t ∈ Icc lo (lo+root)) : t ∈ Icc (0:ℝ) 4 := by
    obtain ⟨a,b⟩ := chart_central s.lane_pos (Ioo_subset_Icc_self (s.root_inside h))
    exact ⟨by linarith,by linarith⟩
  by_cases hterminal : q.val=2*k
  · have hq : q.val/2=k := by omega
    rw [event_terminal D l hterminal,hq] at hx ⊢
    have hw := D.width_pos k le_rfl
    obtain ⟨a,b⟩ := abs_le.mp hx
    have hband : chart lane t ∈ band D T (.inr l) := by
      change D.daughter l k-2*T*D.width k ≤ _ ∧ _ ≤ D.daughter l k+5*T*D.width k
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr s.margin) hw.le]
    obtain ⟨hp,hs,ha⟩ := leaf_core s.geometry s.margin s.lane_pos s.root_inside v hv l hx s.leaf_displacement
    exact ⟨hb (s.geometry.bounds _ hband),hp,hs.trans s.leaf_velocity,fun j hj => by omega,
      fun j hj => by omega,fun _ => ha⟩
  let j : Fin k := ⟨q.val/2,by omega⟩
  have hw := D.width_pos j j.isLt.le
  have hq : q.val=2*j.val ∨ q.val=2*j.val+1 := by dsimp [j]; omega
  rcases hq with hi|hi
  · rw [event_marker D l j.isLt hi] at hx ⊢
    obtain ⟨a,b⟩ := abs_le.mp hx
    let m : ↥(markerSet D) := ⟨(j.val,D.marker l j),marker_mem D l j⟩
    have hband : chart lane t ∈ band D T (.inl m) := by
      change D.marker l j-5*T*D.width j ≤ _ ∧ _ ≤ D.marker l j+7*T*D.width j
      change -(D.width j/32) ≤ _ at a
      change _ ≤ D.width j/32 at b
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr s.margin) hw.le]
    obtain ⟨hp,hs,hr⟩ := marker_core s.geometry s.margin s.lane_pos s.root_inside v l j hx (s.marker_displacement _ j.isLt _ _)
    refine ⟨hb (s.geometry.bounds _ hband),hp,hs.trans (s.marker_velocity _ j.isLt),?_,fun j' h => by omega,fun h => (hterminal h).elim⟩
    intro j' h
    have he : j'=j := Fin.ext (by omega)
    subst j'; exact hr
  · rw [event_bridge D l j.isLt hi] at hx ⊢
    obtain ⟨a,b⟩ := abs_le.mp hx
    have hband : chart lane t ∈ Icc (D.bridge l j-2*T*D.width j) (D.bridge l j+2*T*D.width j) := by
      change -(D.width j/32) ≤ _ at a
      change _ ≤ D.width j/32 at b
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr s.margin) hw.le]
    obtain ⟨hp,hs⟩ := bridge_core s.geometry s.margin s.lane_pos s.root_inside v l j hx
    refine ⟨hb (s.geometry.bridge _ _ hband).1,?_,?_,fun j' h => by omega,fun _ _ => hs,fun h => (hterminal h).elim⟩
    · rw [hp]; linarith
    · rw [hs,sub_self,abs_zero]; exact D.velocityWidth_pos.le

/-- This theorem refers to an actual model input, manufactured by executing
the prepared segment after arbitrary earlier banks from physical rest. -/
theorem LaneSettings.observed_core {D : ScoreDesign k S} {T lo root lane : ℝ} (s : LaneSettings D T lo root lane)
    {J : ℕ} {P : ℝ} (hP : 4 < P) (v : Fin (J*S) → ℝ) (hv : ∀ i, |v i| ≤ 1)
    (L : ℝ≥0) (hL : J*P ≤ L) (ss vv : List Segment) (hs : position (programInput ss) (duration ss)=0)
    (hvs : velocity (programInput ss) (duration ss)=0) (i : Fin J) (l : Fin S)
    (geom : TreeGeometry D l T) {x : ArmTimes k}
    (hx : x ∈ Icc (D.clockLo l ((duration ss:ℝ)+i.val*P) lane) (D.clockHi l ((duration ss:ℝ)+i.val*P) lane)) :
    let u := programInput ((ss++[(arrayPath D J P T lane v).segment L])++vv)
    Core D u l lane x := by
  let start := (duration ss:ℝ)+i.val*P
  let u := programInput ((ss++[(arrayPath D J P T lane v).segment L])++vv)
  let p := localPass D T lane (fun l => v (finProdFinEquiv (i,l)))
  have sample (q) := s.core_sample l (fun l => v (finProdFinEquiv (i,l))) (fun l => hv _)
    (D.clock_core_position l start s.lane_pos (i:=q) (t:=x q) ⟨hx.1 q,hx.2 q⟩)
  have sample' (q) : position u (x q)=p.displacement (x q-start) ∧ velocity u (x q)=p.speed (x q-start)/2 := by
    have ht := (sample q).1
    have eq : x q-(duration ss:ℝ)-i.val*P=x q-start := by dsimp [start]; ring
    have hP₀ : 0 ≤ P := by linarith
    have hn : (i.val:ℝ)+1 ≤ J := by exact_mod_cast i.isLt
    change x q-((duration ss:ℝ)+i.val*P) ∈ Icc (0:ℝ) 4 at ht
    have htime : x q-duration ss ∈ Icc (0:ℝ) L := by
      constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg i.val) hP₀,mul_le_mul_of_nonneg_right hn hP₀,ht.1,ht.2]
    have h := s.executed_pass hP v hv L ss vv hs hvs i htime (eq.symm ▸ ht)
    rwa [add_sub_cancel,eq] at h
  apply Core.of_calibration D u l lane x (fun q => (sample' q).1 ▸ (sample q).2.1)
    geom.descendant geom.widths (fun q => (sample' q).2 ▸ (sample q).2.2.1)
  · intro j
    let q : Fin (2*k+1) := ⟨2*j.val,by omega⟩
    have h : atLabel x (2*j.val)=x q := by apply congrArg x; apply Fin.ext; exact Nat.mod_eq_of_lt q.isLt
    rw [h,(sample' q).1,(sample' q).2]
    exact (sample q).2.2.2.1 _ rfl
  · intro j
    let q : Fin (2*k+1) := ⟨2*j.val+1,by omega⟩
    have h : atLabel x (2*j.val+1)=x q := by apply congrArg x; apply Fin.ext; exact Nat.mod_eq_of_lt q.isLt
    rw [h,(sample' q).2]
    exact (sample q).2.2.2.2.1 _ rfl

end PredictiveMemory.CubicExperiment.Calendar
