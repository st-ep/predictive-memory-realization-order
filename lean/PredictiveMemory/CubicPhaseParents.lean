import PredictiveMemory.CubicPhaseDisplacements

noncomputable section
open Set Real
namespace PredictiveMemory.CubicExperiment.PhaseGate
open ScoreDesign
variable {k S : ℕ}

def idx {k : ℕ} (j : ℕ) (h : j ≤ 2*k) : Fin (2*k+1) := ⟨j,by omega⟩

theorem at_idx (x : ArmTimes k) (j : ℕ) (h : j ≤ 2*k) : atLabel x j = x (idx j h) := by
  exact congrArg x (Fin.ext (Nat.mod_eq_of_lt (by omega)))

def anchor (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (x : ArmTimes k) : ℕ → ℝ
  | 0 => 0
  | j+1 => position u (atLabel x (2*j))+velocity u (atLabel x (2*j))-
      velocity u (atLabel x (2*j+1))-D.marker l j

def offset (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (x : ArmTimes k)
    (j : ℕ) (q : Fin (2*k+1)) := position u (x q)-anchor D u l x j-D.center l j q

def Good (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (x : ArmTimes k) (T : ℝ) (j : ℕ) :=
  ∀ q : Fin (2*k+1), 2*j ≤ q.val → |offset D u l x j q| ≤ T^2*D.width j

def shift (D : ScoreDesign k S) (l : Fin S) (j : ℕ) (q : Fin (2*k+1)) :=
  -(D.center l (j+1) q-D.marker l j)

def atGate (u : Input 1) (x : ArmTimes k) (j : ℕ) (q : Fin (2*k+1)) :=
  arguments u (atLabel x (2*k)) (x q) (atLabel x (2*j)) (atLabel x (2*j+1))

theorem offset_argument (D : ScoreDesign k S) (l : Fin S) (u : Input 1) (x : ArmTimes k)
    (F : Formula 5) (hF : F.weights=weights) (j : ℕ) (q : Fin (2*k+1)) :
    F.argument (shift D l j q) (atGate u x j q) = offset D u l x (j+1) q := by
  rw [Formula.argument,hF,atGate,argument_eq]
  simp only [offset,anchor,shift]
  ring

theorem center_deep (D : ScoreDesign k S) (l : Fin S) {T : ℝ} (h : TreeGeometry D l T)
    {j : ℕ} {q : Fin (2*k+1)} (hj : j ≤ q.val/2) :
    |D.eventCenter l q-D.center l j q| ≤ D.width j/4 := by
  rcases hj.eq_or_lt with he | hl
  · rw [he]; simp only [eventCenter,sub_self,abs_zero]
    exact div_nonneg (D.width_pos _ (by omega)).le (by norm_num)
  · exact h.descendant q j hl

theorem shift_bound (D : ScoreDesign k S) (l : Fin S) {T : ℝ} (h : TreeGeometry D l T)
    (hT : 1 ≤ T) (j : Fin k) (q : Fin (2*k+1)) (hq : 2*(j.val+1) ≤ q.val) :
    |shift D l j q| ≤ 21*T*D.width j := by
  have hc := center_interval h (zero_le_one.trans hT) j.isLt q.val
  have ha := abs_le.mp (center_deep D l h (q:=q) (j:=j.val+1) (by omega))
  have hb := abs_le.mp (center_deep D l h (q:=q) (j:=j.val) (by omega))
  have hw := h.widths j (j.val+1) (by omega) (by omega)
  have wp := D.width_pos j j.isLt.le
  have tp := mul_le_mul_of_nonneg_right hT wp.le
  rw [shift,abs_neg,abs_le]
  constructor <;> nlinarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,hw,tp,wp.le]

theorem offset_bound (D : ScoreDesign k S) (l : Fin S) (u : Input 1) {T : ℝ} (h : TreeGeometry D l T)
    (hT : 1 ≤ T) (x : ArmTimes k) (hx : x ∈ armEvents k) (j : Fin k) (q : Fin (2*k+1))
    (hq : 2*(j.val+1) ≤ q.val) (size : 21*T*D.width j ≤ 1) :
    |offset D u l x (j+1) q| ≤ 32 := by
  let r := idx (k:=k) (2*j.val) (by omega)
  let z := idx (k:=k) (2*j.val+1) (by omega)
  have hr : atLabel x (2*j.val) = x r := at_idx .. 
  have hz : atLabel x (2*j.val+1) = x z := at_idx ..
  have nonn (i) := hx.1.trans (hx.2 i).1
  have bounds (i) := address_bounds u (nonn i)
  have hs := (shift_bound D l h hT j q hq).trans size
  rw [shift,abs_neg,abs_le] at hs
  have bq := (abs_le.mp (bounds q).1)
  have vq := abs_le.mp (bounds q).2
  have bz := abs_le.mp (bounds z).1
  have br := (abs_le.mp (bounds r).1)
  have vr := (abs_le.mp (bounds r).2)
  have vz := (abs_le.mp (bounds z).2)
  simp only [offset,anchor,hr,hz,position,velocity,abs_le]
  constructor <;> linarith only [vq.1,vq.2,bz.1,bz.2,bq.1,bq.2,br.1,br.2,vr.1,vr.2,vz.1,vz.2,hs.1,hs.2]

/-- The four parent gates have a common reference. On this set their
spatial deviations control every chronological displacement in the child. -/
theorem parent_window (D : ScoreDesign k S) (l : Fin S) (u : Input 1) {T : ℝ} (g : TreeGeometry D l T)
    (hT : 1 ≤ T) (x : ArmTimes k) (hx : x ∈ armEvents k) (j : Fin k) (q : Fin (2*k+1))
    (hq : 2*(j.val+1) ≤ q.val) (good : Good D u l x T j)
    (hshort : atLabel x (2*k)-atLabel x 0 ≤ 1/1000) (hv : 3/100 ≤ velocity u (atLabel x 0)) :
    ∀ i, atGate u x j q i ∈ Icc (0:ℝ) (1000*T^2*D.width j) := by
  let t := idx (k:=k) (2*k) le_rfl
  let r := idx (k:=k) (2*j.val) (by omega)
  let z := idx (k:=k) (2*j.val+1) (by omega)
  have ht : atLabel x (2*k)=x t := at_idx ..
  have hr : atLabel x (2*j.val)=x r := at_idx ..
  have hz : atLabel x (2*j.val+1)=x z := at_idx ..
  have jt : 2*j.val ≤ t.val := by dsimp [t,idx]; omega
  have dr := abs_le.mp (good t jt)
  have wc (i : Fin (2*k+1)) (hi : 2*j.val ≤ i.val) :
      position u (atLabel x (2*k))-position u (x i) ≤ 22*T^2*D.width j := by
    have aa := abs_le.mp (good i hi)
    have ct := center_interval g (zero_le_one.trans hT) j.isLt t.val
    have ci := center_interval g (zero_le_one.trans hT) j.isLt i.val
    have w := (D.width_pos j j.isLt.le).le
    have tw : T*D.width j ≤ T^2*D.width j := mul_le_mul_of_nonneg_right
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr hT) (zero_le_one.trans hT)]) w
    rw [ht]
    unfold offset at dr aa
    linarith only [dr.2,aa.1,ct.2,ci.1,tw]
  have cover : ∀ y ∈ ({x q,x r,x z}:Set ℝ),
      position u (atLabel x (2*k))-position u y ≤ 22*T^2*D.width j := by
    intro y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl|rfl|rfl
    · exact wc q (by omega)
    · exact wc r le_rfl
    · exact wc z (by dsimp [z,idx]; omega)
  intro i
  have e := short_range hx.1 hshort hv (hx.2 q) (hx.2 r) (hx.2 z) cover i
  rw [atGate,hr,hz]
  refine ⟨e.1,e.2.trans ?_⟩
  have p := mul_nonneg (sq_nonneg T) (D.width_pos j j.isLt.le).le
  linarith only [p]

end PredictiveMemory.CubicExperiment.PhaseGate
