import PredictiveMemory.BExperimentBankPatches

/-! The finite prepared trajectory in one pass. Disjoint patches determine
its exact physical displacement, velocity, acceleration, and input. -/
noncomputable section
open Real Set Filter
open scoped BigOperators
namespace PredictiveMemory.CubicExperiment.Calendar
open PreparedPath
variable {k S : ℕ}

inductive Component where
  | pos
  | speed
  | acc
  | drive

def val (p : PreparedPath) : Component → ℝ → ℝ
  | .pos => p.displacement
  | .speed => p.speed
  | .acc => p.acceleration
  | .drive => p.drive

theorem val_zero {p : PreparedPath} {t : ℝ} (h : p.displacement t=0 ∧ p.speed t=0 ∧ p.acceleration t=0) :
    ∀ c, val p c t=0 := by
  intro c; cases c <;> simp [val,drive,h]

theorem val_scale (a : ℝ) (p : PreparedPath) (c : Component) (t : ℝ) :
    val (scale a p) c t = a*val p c t := by cases c <;> (simp [val,scale,drive]; try ring)

theorem val_shift (s : ℝ) (p : PreparedPath) (c : Component) (t : ℝ) :
    val (shift s p) c t = val p c (t-s) := by cases c <;> rfl

theorem val_superpose {M : ℕ} (base : PreparedPath) (patch : Fin M → PreparedPath) (v : Fin M → ℝ)
    (c : Component) (t : ℝ) : val (superpose base patch v) c t = val base c t + ∑ i, v i*val (patch i) c t := by
  cases c <;> first | rfl | simp [val,drive_superpose,arrayDrive]

def leafPath (lane T w m : ℝ) : PreparedPath :=
  let h := w/(2*lane)
  scale (1/10) (leafPulse (crossing lane m-h/2) h ((7/4:ℝ)*T*h))

def patchPath (D : ScoreDesign k S) (T lane : ℝ) : Patch D → PreparedPath
  | .inl m => markerPulse lane (crossing lane m.val.2) (T*D.width m.val.1/lane)
  | .inr l => leafPath lane T (D.width k) (D.daughter l k)

def patchValue (D : ScoreDesign k S) (v : Fin S → ℝ) : Patch D → ℝ
  | .inl _ => 1
  | .inr l => v l

def localPass (D : ScoreDesign k S) (T lane : ℝ) (v : Fin S → ℝ) : PreparedPath :=
  let e := Fintype.equivFin (Patch D)
  superpose (nominal lane) (fun i => patchPath D T lane (e.symm i)) (fun i => patchValue D v (e.symm i))

theorem localPass_val (D : ScoreDesign k S) (T lane : ℝ) (v : Fin S → ℝ) (c : Component) (t : ℝ) :
    val (localPass D T lane v) c t = val (nominal lane) c t + ∑ p : Patch D, patchValue D v p*val (patchPath D T lane p) c t := by
  rw [localPass,val_superpose]
  congr 1
  exact Equiv.sum_comp (Fintype.equivFin (Patch D)).symm (fun p => patchValue D v p*val (patchPath D T lane p) c t)

theorem patch_off (D : ScoreDesign k S) {T lane : ℝ} (hT : 1 ≤ T) (hl : 0 < lane)
    (p : Patch D) {t : ℝ} (ht : chart lane t ∉ band D T p) (c : Component) :
    val (patchPath D T lane p) c t=0 := by
  cases p with
  | inl m =>
    obtain ⟨l,j,hj⟩ := marker_witness D m
    have hwidth : 0 < D.width m.val.1 := hj ▸ D.width_pos _ j.isLt.le
    have hTw : 0 < T*D.width m.val.1 := mul_pos (by linarith) hwidth
    apply val_zero (p:=markerPulse lane (crossing lane m.val.2) (T*D.width m.val.1/lane))
    apply markerPulse_off (div_pos hTw hl)
    intro h
    obtain ⟨a,b⟩ := (marker_clock (T:=T) (w:=D.width m.val.1) hl).mp h
    exact ht ⟨by linarith,by linarith⟩
  | inr l =>
    let h := D.width k/(2*lane)
    let d := (7/4:ℝ)*T*h
    have hh : 0 < h := div_pos (D.width_pos k le_rfl) (by positivity)
    have hd : 0 ≤ d := by dsimp [d]; positivity [show 0 < T by linarith]
    change val (scale _ _) c t=0
    rw [val_scale]
    apply mul_eq_zero_of_right
    apply val_zero (leafPulse_off hh.le hd _)
    exact fun h' => ht (leaf_clock hT (D.width_pos k le_rfl) hl h')

theorem localPass_at {D : ScoreDesign k S} {T lo root lane : ℝ} (hD : PatchGeometry D T lo root)
    (hT : 1 ≤ T) (hl : 0 < lane) (v : Fin S → ℝ) (c : Component) (p : Patch D) {t : ℝ}
    (ht : chart lane t ∈ band D T p) : val (localPass D T lane v) c t =
      val (nominal lane) c t+patchValue D v p*val (patchPath D T lane p) c t := by
  rw [localPass_val]
  congr 1
  apply Finset.sum_eq_single p _ (by simp)
  intro q _ hq
  rw [patch_off D hT hl q (fun h => hq (hD.disjoint q p h ht)),mul_zero]

theorem localPass_plain (D : ScoreDesign k S) {T lane : ℝ} (hT : 1 ≤ T) (hl : 0 < lane)
    (v : Fin S → ℝ) (c : Component) {t : ℝ} (ht : ∀ p, chart lane t ∉ band D T p) :
    val (localPass D T lane v) c t=val (nominal lane) c t := by
  simp only [localPass_val,fun p => patch_off D hT hl p (ht p) c,mul_zero,Finset.sum_const_zero,add_zero]

/-- All simultaneously executed pulses obey the physical input constraint
uniformly in the signs, leaf count, and number of marker levels. -/
theorem localPass_drive {D : ScoreDesign k S} {T lo root lane : ℝ} (hD : PatchGeometry D T lo root)
    (hT : 1 ≤ T) (hl : 0 < lane) (hl' : lane ≤ 1/20) (v : Fin S → ℝ) (hv : ∀ l, |v l| ≤ 1)
    (hM : ∀ j < k, ∀ τ t, |(markerPulse lane τ (T*D.width j/lane)).drive t| ≤ 1/4)
    (hL : 2*((7/4:ℝ)*T*(D.width k/(2*lane)))+D.width k/(2*lane) ≤ 1/32) (t : ℝ) :
    |(localPass D T lane v).drive t| ≤ 59/60 := by
  have hn : |val (nominal lane) .drive t| ≤ 11/15 := nominal_drive hl.le hl' t
  change |val (localPass D T lane v) .drive t| ≤ _
  by_cases h : ∃ p, chart lane t ∈ band D T p
  · obtain ⟨p,hp⟩ := h
    rw [localPass_at hD hT hl v .drive p hp]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    have hbound : |val (patchPath D T lane p) .drive t| ≤ 1/4 := by
      cases p with
      | inl m =>
        obtain ⟨l,j,hm⟩ := marker_witness D m
        change |(markerPulse lane _ _).drive t| ≤ _
        rw [hm]; exact hM _ j.isLt _ _
      | inr l =>
        have hw : 0 < D.width k/(2*lane) := div_pos (D.width_pos _ le_rfl) (by positivity)
        apply leaf_drive_quarter hw.le _ (by norm_num) hL
        positivity [show 0 < T by linarith]
    have hvalue : |patchValue D v p| ≤ 1 := by cases p <;> simp [patchValue,hv]
    linarith [mul_le_mul hvalue hbound (abs_nonneg _) zero_le_one]
  · push_neg at h
    rw [localPass_plain D hT hl v .drive h]
    linarith

end PredictiveMemory.CubicExperiment.Calendar
