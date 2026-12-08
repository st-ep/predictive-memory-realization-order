import PredictiveMemory.BExperimentBankClock
import PredictiveMemory.BExperimentBankOrientation

/-! A surviving short arm lies wholly in a single cycle of its intended lane.
Its location is determined by the genuine root marker in a complete history. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped NNReal
namespace PredictiveMemory.CubicExperiment.Calendar.Schedule
open Replay ScoreDesign
variable {k S J : ℕ} {D : ScoreDesign k S}

def within (k : ℕ) (a : ℝ) : Set (ArmTimes k) := Icc (fun _ => a) (fun _ => a+4)

theorem within_iff (x : ArmTimes k) (a : ℝ) : x ∈ within k a ↔ ∀ i, x i-a ∈ Icc (0:ℝ) 4 := by
  constructor
  · intro h i; exact ⟨sub_nonneg.mpr (h.1 i),by linarith [h.2 i]⟩
  · intro h; exact ⟨fun i => sub_nonneg.mp (h i).1,fun i => by linarith [(h i).2]⟩

theorem phase_identified {p q : Bool} {x : ℝ} (h₁ : |x-lane p| ≤ 1/2000) (h₂ : |x-lane q| < 1/1000) : p=q := by
  cases p <;> cases q <;> try rfl
  all_goals simp only [lane,Bool.false_eq_true,if_false,if_true] at h₁ h₂; exfalso
  all_goals linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_lt.mp h₂).1,(abs_lt.mp h₂).2]

theorem root_cycle (g : Schedule D J) (ps : List (WriteSphere (J*S/4))) (hR : 0 < ps.length)
    (side read : Bool) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (ps.length*blockLength J g.P g.H))
    (hx : position (g.input ps side) t ∈ Icc g.rootLo (g.rootLo+g.rootLength))
    (hv : |velocity (g.input ps side) t-lane read| < 1/1000) :
    ∃ b : Fin ps.length, ∃ i : Fin J, t-g.start b i read ∈ Icc (4/3:ℝ) (7/3) := by
  obtain ⟨b,hb⟩ := cover_clock hR ht
  let base := (b.val:ℝ)*blockLength J g.P g.H
  have hd : (duration (earlier g.B side ps b):ℝ) = base := prefix_time .. 
  have h0 : 0 < velocity (g.input ps side) t := by
    have hg : (1/1000:ℝ) ≤ lane read := by cases read <;> norm_num [lane]
    linarith [(abs_lt.mp hv).1]
  have phase : ∃ ph : Bool, t ∈ Icc (duration (g.phasePrefix ps side ph b):ℝ) ((duration (g.phasePrefix ps side ph b):ℝ)+g.segLength ph) := by
    by_cases hcut : t ≤ base+g.H
    · refine ⟨false,?_⟩
      change t ∈ Icc (duration (earlier g.B side ps b):ℝ) ((duration (earlier g.B side ps b):ℝ)+g.H)
      rw [hd]; exact ⟨hb.1,hcut⟩
    · refine ⟨true,?_⟩
      change t ∈ Icc (duration (earlier g.B side ps b++g.B.writes _):ℝ) ((duration (earlier g.B side ps b++g.B.writes _):ℝ)+((J*g.P+2*g.H:ℝ≥0):ℝ))
      rw [show (duration (earlier g.B side ps b++g.B.writes (if side then chosen ps b else -chosen ps b)):ℝ)=(duration (earlier g.B side ps b):ℝ)+g.H from start_write _ _,hd]; push_cast
      refine ⟨(lt_of_not_ge hcut).le,?_⟩
      have h₁ : t ≤ base+blockLength J g.P g.H := hb.2
      unfold blockLength at h₁; linarith
  obtain ⟨ph,hph⟩ := phase
  have hinput := g.input_eq ps side ph b
  rw [hinput] at hx h0
  obtain ⟨i,hi,hv'⟩ := (g.settings ph).locate_root g.period _ (bins_bound ps side ph b) _ _ _ (g.prefix_rest ps side ph b) hph hx h0
  rw [← hinput] at hv'
  have he := phase_identified hv' hv; subst ph
  exact ⟨b,i,(g.prefix_start ps side read b i) ▸ hi⟩

/-- The root in the actual packed chart selects the lane. Span one suffices
to put all following labels in that same four-unit cycle, whatever their order. -/
theorem arm_location (g : Schedule D J) (ps : List (WriteSphere (J*S/4))) (hR : 0 < ps.length)
    (side read : Bool) (l : Fin S) (x : ArmTimes k) {δ : ℝ}
    (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1) (hsp : ∀ z, g.margin ≤ |z| → D.bell z ≤ δ)
    (hve : ∀ z, 1/1000 ≤ |z-lane read| → D.bell ((z-lane read)/D.velocityWidth) ≤ δ)
    (hgate : δ < D.lastGate (g.input ps side) l (lane read) 0 x)
    (hr : atLabel x 0 ∈ Icc (0:ℝ) (ps.length*blockLength J g.P g.H))
    (hend : atLabel x (2*k)-atLabel x 0 ≤ 1) (horder : ∀ i, x i ∈ Icc (atLabel x 0) (atLabel x (2*k))) :
    ∃ b : Fin ps.length, ∃ i : Fin J, x ∈ within k (g.start b i read) := by
  obtain ⟨hpos,hvel⟩ := D.selected_gate (g.input ps side) l (lane read) x hB hsp hve 0 hgate
  let j : Fin k := ⟨0,D.depth_pos⟩
  let m : ↥(markerSet D) := ⟨(0,D.marker l 0),marker_mem D l j⟩
  have h₀ : atLabel x 0=x 0 := by simp [atLabel]
  have hcent : D.lastCenter (g.input ps side) l 0 x=D.marker l 0 := by simp [lastCenter,ScoreDesign.center,D.depth_pos.ne]
  rw [hcent] at hpos
  have hx : position (g.input ps side) (x 0) ∈ band D g.margin (.inl m) := by
    change D.marker l 0-5*g.margin*D.width 0 ≤ _ ∧ _ ≤ D.marker l 0+7*g.margin*D.width 0
    simp only [Fin.val_zero,Nat.zero_div] at hpos
    have hh := mul_nonneg (show 0 ≤ g.margin by linarith [g.writeLane.margin]) (D.width_pos 0 (Nat.zero_le _)).le
    constructor <;> nlinarith [(abs_le.mp hpos).1,(abs_le.mp hpos).2]
  obtain ⟨b,i,hit⟩ := g.root_cycle ps hR side read (h₀ ▸ hr) (g.writeLane.geometry.bounds _ hx) hvel
  exact ⟨b,i,(within_iff ..).mpr (short_arm_inside x _ (h₀.symm ▸ hit) hend horder)⟩

theorem arm_sign (g : Schedule D J) (ps : List (WriteSphere (J*S/4))) (side read : Bool) (l : Fin S)
    (b : Fin ps.length) (i : Fin J) {x : ArmTimes k} {δ : ℝ} (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1)
    (hsp : ∀ z, g.margin ≤ |z| → D.bell z ≤ δ) (hve : ∀ z, 1/1000 ≤ |z-lane read| → D.bell ((z-lane read)/D.velocityWidth) ≤ δ)
    (hgate : ∀ q, δ < D.lastGate (g.input ps side) l (lane read) q x) (hx : x ∈ within k (g.start b i read))
    (hterm : terminalMark (g.input ps side) (atLabel x (2*k)) =
      (localPass D g.margin (lane read) (fun l => bins ps side read b (finProdFinEquiv (i,l)))).acceleration (atLabel x (2*k)-g.start b i read)) :
    ∃ a : ℝ, 0 ≤ a ∧ D.arm (g.input ps side) l (lane read) x*terminalMark (g.input ps side) (atLabel x (2*k))=
      a*bins ps side read b (finProdFinEquiv (i,l)) :=
  oriented_arm (g.settings read) (by cases read <;> norm_num [lane]) (fun l => bins ps side read b (finProdFinEquiv (i,l))) (fun l => bins_bound ..) (g.input ps side) l x (g.start b i read) hB hsp hve hgate
    (fun q => g.slot_states ps side read b i ((within_iff ..).mp hx q)) hterm

end PredictiveMemory.CubicExperiment.Calendar.Schedule
