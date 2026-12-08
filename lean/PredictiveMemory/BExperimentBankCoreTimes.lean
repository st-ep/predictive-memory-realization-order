import PredictiveMemory.BExperimentBankCore
import PredictiveMemory.BExperimentBankPulseBounds
import PredictiveMemory.CubicRateSize

/-! Clock windows of the positive signed core. Their volume is the manuscript's
U on each arm times a fixed constant depending only on depth and lane. -/
noncomputable section
open Real MeasureTheory Set
open scoped NNReal BigOperators
namespace PredictiveMemory.CubicExperiment.ScoreDesign
variable {k S : ℕ}

def eventCenter (D : ScoreDesign k S) (l : Fin S) (i : Fin (2*k+1)) :=
  D.center l (i.val/2) i

def clockLo (D : ScoreDesign k S) (l : Fin S) (start lane : ℝ) (i : Fin (2*k+1)) :=
  start+Calendar.crossing lane (D.eventCenter l i) - D.width (i.val/2)/(64*lane)

def clockHi (D : ScoreDesign k S) (l : Fin S) (start lane : ℝ) (i : Fin (2*k+1)) :=
  start+Calendar.crossing lane (D.eventCenter l i) + D.width (i.val/2)/(64*lane)

theorem clockLo_le (D : ScoreDesign k S) (l : Fin S) (start : ℝ) {lane : ℝ} (hl : 0 < lane) :
    D.clockLo l start lane ≤ D.clockHi l start lane := by
  intro i
  have hi := D.width_pos _ (show i.val/2 ≤ k by omega)
  unfold clockLo clockHi
  linarith [show 0 ≤ D.width (i.val/2)/(64*lane) by positivity]

theorem clock_volume (D : ScoreDesign k S) (l : Fin S) (start lane : ℝ) :
    ∏ i, (D.clockHi l start lane i-D.clockLo l start lane i) =
      D.widthMass / (32*lane)^(2*k+1) := by
  have e (i : Fin (2*k+1)) : D.clockHi l start lane i-D.clockLo l start lane i=D.width (i.val/2)/(32*lane) := by
    unfold clockHi clockLo; ring
  simp only [e,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,width_product,widthMass]

/-- On every time in its core window, the nominal clock coordinate differs by
at most one thirty-second of the current site's width. -/
theorem clock_core_position (D : ScoreDesign k S) (l : Fin S) (start : ℝ) {lane : ℝ} (hl : 0 < lane)
    {i : Fin (2*k+1)} {t : ℝ} (ht : t ∈ Icc (D.clockLo l start lane i) (D.clockHi l start lane i)) :
    |Calendar.chart lane (t-start) - D.eventCenter l i| ≤ D.width (i.val/2)/32 := by
  have he := Calendar.chart_difference hl (D.eventCenter l i) (t-start)
  rw [he,abs_le]
  obtain ⟨ha,hb⟩ := ht
  unfold clockLo at ha; unfold clockHi at hb
  have hquot : lane*(D.width (i.val/2)/(64*lane))=D.width (i.val/2)/64 := by field_simp
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left ha hl.le,mul_le_mul_of_nonneg_left hb hl.le]

structure TreeGeometry (D : ScoreDesign k S) (l : Fin S) (T : ℝ) : Prop where
  separated : ∀ j < k, D.bridge l j = D.marker l j + 10*T*D.width j ∧
    D.daughter l j = D.marker l j + 20*T*D.width j
  descendant : ∀ (q : Fin (2*k+1)) j, j < q.val/2 → |D.eventCenter l q - D.center l j q| ≤ D.width j/4
  widths : ∀ i j, i ≤ j → j ≤ k → D.width j ≤ D.width i

/-- Although the box permits all permutations of the internal times, these
small positive-core windows occur in branch order and obey both endpoint cuts. -/
theorem TreeGeometry.ordered {D : ScoreDesign k S} {l : Fin S} {T : ℝ} (h : TreeGeometry D l T)
    (hT : 1 ≤ T) {q r : Fin (2*k+1)} (hqr : q < r) :
    D.eventCenter l q + D.width (q.val/2)/32 ≤ D.eventCenter l r - D.width (r.val/2)/32 := by
  let i := q.val/2
  let j := r.val/2
  have hr : j ≤ k := by dsimp [j]; omega
  have hq : i < k := by dsimp [i]; omega
  have hij : i ≤ j := by dsimp [i,j]; omega
  have hwidth := D.width_pos i hq.le
  have hs := h.separated i hq
  have hT' := mul_nonneg (sub_nonneg.mpr hT) hwidth.le
  rcases hij.eq_or_lt with he | he
  · have hqi : q.val=2*i := by dsimp [i,j] at *; omega
    have hri : r.val=2*i+1 := by dsimp [i,j] at *; omega
    have e₁ : D.eventCenter l q = D.marker l i := by
      change D.center l i q = _; simp only [center,hq.ne,hqi,if_false,if_true]
    have e₂ : D.eventCenter l r = D.bridge l i := by
      change D.center l j r = _
      rw [← he]; simp [center,hq.ne,hri]
    change D.eventCenter l q + D.width i/32 ≤ D.eventCenter l r-D.width j/32
    rw [← he,e₁,e₂,hs.1]; nlinarith
  · have hanc : D.center l i r=D.daughter l i := by
      have hi : 2*i+1 < r.val := by dsimp [j] at he; omega
      simp [center,hq.ne,show r.val≠2*i by omega,show r.val≠2*i+1 by omega]
    have hr' := (abs_le.mp (h.descendant r i he)).1
    rw [hanc] at hr'
    have hu : D.eventCenter l q ≤ D.bridge l i := by
      have H : q.val=2*i ∨ q.val=2*i+1 := by dsimp [i]; omega
      change D.center l i q ≤ _
      rcases H with H | H
      · simp [center,hq.ne,H,hs.1]
        nlinarith
      · simp [center,hq.ne,H]
    change D.eventCenter l q + D.width i/32 ≤ D.eventCenter l r-D.width j/32
    rw [hs.2] at hr'
    rw [hs.1] at hu
    nlinarith [h.widths i j hij hr]

theorem TreeGeometry.ordered_times {D : ScoreDesign k S} {l : Fin S} {T : ℝ} (h : TreeGeometry D l T)
    (hT : 1 ≤ T) (start : ℝ) {lane : ℝ} (hl : 0 < lane)
    {x : ArmTimes k} (hx : x ∈ Icc (D.clockLo l start lane) (D.clockHi l start lane)) :
    Monotone x := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hij
  · rfl
  have h₁ := D.clock_core_position l start hl (i:=i) (t:=x i) ⟨hx.1 i,hx.2 i⟩
  have h₂ := D.clock_core_position l start hl (i:=j) (t:=x j) ⟨hx.1 j,hx.2 j⟩
  have H := h.ordered hT hij
  have hh := (abs_le.mp h₁).2
  have hh' := (abs_le.mp h₂).1
  unfold Calendar.chart at hh hh'
  by_contra! hr
  nlinarith [mul_lt_mul_of_pos_left hr hl]


/-- The true within-arm span on the positive box is of order T times the
root width, independently of the total duration of the enclosing bank. -/
theorem TreeGeometry.span_bound {D : ScoreDesign k S} {l : Fin S} {T : ℝ} (h : TreeGeometry D l T)
    (hT : 1 ≤ T) (start : ℝ) {lane : ℝ} (hl : 0 < lane)
    {x : ArmTimes k} (hx : x ∈ Icc (D.clockLo l start lane) (D.clockHi l start lane)) :
    0 ≤ atLabel x (2*k)-atLabel x 0 ∧ atLabel x (2*k)-atLabel x 0 ≤ 11*T*D.width 0/lane := by
  let last : Fin (2*k+1) := Fin.last (2*k)
  have hk := D.depth_pos
  have ha : atLabel x (2*k)=x last := by
    apply congrArg x
    apply Fin.ext
    exact Nat.mod_eq_of_lt (by omega)
  have hb : atLabel x 0=x 0 := by simp [atLabel]
  rw [ha,hb]
  refine ⟨sub_nonneg.mpr (h.ordered_times hT start hl hx (Fin.zero_le _)),?_⟩
  have e₀ : D.eventCenter l 0=D.marker l 0 := by simp [eventCenter,center,Nat.ne_of_lt hk]
  have e₁ : D.center l 0 last=D.daughter l 0 := by
    simp [center,last,Nat.ne_of_lt hk,show 2*k≠0 by omega,show 2*k≠1 by omega]
  have hd := h.descendant last 0 (by dsimp [last]; omega)
  rw [e₁] at hd
  have e := (h.separated 0 hk).2
  have h₁ := (abs_le.mp (D.clock_core_position l start hl (i:=last) (t:=x last) ⟨hx.1 last,hx.2 last⟩)).2
  have h₀ := (abs_le.mp (D.clock_core_position l start hl (i:=0) (t:=x 0) ⟨hx.1 0,hx.2 0⟩)).1
  have hw := D.width_pos 0 (Nat.zero_le _)
  have hw' := h.widths 0 k (Nat.zero_le _) le_rfl
  rw [show last.val/2=k by dsimp [last]; omega] at h₁
  rw [e₀] at h₀
  simp only [Fin.val_zero,Nat.zero_div] at h₀
  unfold Calendar.chart at h₁ h₀
  apply (le_div_iff₀ hl).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hT) hw.le,(abs_le.mp hd).2]

end PredictiveMemory.CubicExperiment.ScoreDesign

namespace PredictiveMemory.CubicExperiment.Packing
open ScoreDesign

/-- All static geometric calibration hypotheses hold for the explicit layout. -/
theorem tree_geometry {lo root T : ℝ} {w : ℕ → ℝ} (hT : 1 ≤ T) (hw : ∀ j, 0 < w j)
    {k : ℕ} (hk : 0 < k) (hS : 0 < count root T w k)
    (hmono : ∀ i j, i ≤ j → j ≤ k → w j ≤ w i)
    (B E H κ : ℝ → ℝ) (hB : Continuous B) (hE : Continuous E) (hH : Continuous H) (hκ : Continuous κ)
    (l : Fin (count root T w k)) :
    TreeGeometry (design lo root T w hw k hk hS (by linarith) B E H κ hB hE hH hκ) l T :=
  ⟨fun _ _ => ⟨rfl,rfl⟩,fun q j hj => descendant_center hT hw hk hS B E H κ hB hE hH hκ l q j hj,hmono⟩

end PredictiveMemory.CubicExperiment.Packing
