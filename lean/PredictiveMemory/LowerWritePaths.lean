import PredictiveMemory.LowerWriteBaseline

/-! The terminal inverse rows and the local augmented chart for each
chronological writing cell use the same prefix of signed and reserve events. -/
noncomputable section
open Set Metric Matrix MeasureTheory
open scoped NNReal
namespace PredictiveMemory.LowerFamily.PulseLift
open LowerPulse

def cellLabel {j : ℕ} (c : WriteCell j) : Option Bool :=
  c.source.elim some (fun _ => none)

def pathOfCell {n k j : ℕ} (hk : 0<k) (ξ : Units n k) (i : Fin (n+1))
    (cs : List (WriteCell j)) (l : Fin cs.length) : PathState (extra n+1) :=
  (baselineChart hk ξ (basisRow i) (basisRow_bound i) (cellLabel (cs.get l))).path
    ((((cs.get l).duration:ℝ):ℂ),runRow hk ξ i (eventsOfCells (cs.take l.val)) 0)

def endpointRows {n k : ℕ} (hk : 0<k) (ell : ℝ≥0) (s : WritingSchedule) : LocalRows n k :=
  fun ξ i j => basisRow i j + (baselineState hk ell s ξ i (ySlot j)).re

theorem endpointRows_near {n k : ℕ} (hk : 0<k) (ell : ℝ≥0) (s : WritingSchedule)
    {η : ℝ} (hne : ∀ ξ i, ‖baselineState (n:=n) hk ell s ξ i‖ ≤ η) :
    ∀ ξ i j, |(endpointRows (n:=n) hk ell s ξ - 1) i j| ≤ η := by
  intro ξ i j
  change |basisRow i j + _ - (1 : Matrix (Fin (n+1)) _ ℝ) i j| ≤ η
  have e : basisRow i j = (1 : Matrix (Fin (n+1)) _ ℝ) i j := by
    by_cases he : i=j <;> simp_all [basisRow,Matrix.one_apply,Pi.single_apply]
  rw [e,add_sub_cancel_left]
  exact (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm _ _).trans (hne ξ i))

theorem endpointRows_bound {n k : ℕ} (hk : 0<k) (ell : ℝ≥0) (s : WritingSchedule)
    {η : ℝ} (hne : ∀ ξ i, ‖baselineState (n:=n) hk ell s ξ i‖ ≤ η) (hη : η≤1) :
    ∀ ξ i j, |endpointRows (n:=n) hk ell s ξ i j| ≤ 2 := by
  intro ξ i j
  apply (abs_add_le ..).trans
  have hb := (norm_le_pi_norm (basisRow i) j).trans (basisRow_bound i)
  have hy := (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm _ (ySlot j)).trans (hne ξ i))
  linarith [show |basisRow i j| ≤ 1 from hb]

/-- Euclidean joint Jacobian with exactly the physical terminal inverse rows. -/
theorem endpointJacobian {n k : ℕ} (hk : 0<k) (ξ₀ : Units n k) (ell : ℝ≥0) (s : WritingSchedule)
    {η : ℝ} (hη₀ : 0≤η) (hη : η≤1) (hsmall : (n+1:ℝ)*η<1)
    (hne : ∀ ξ i, ‖baselineState (n:=n) hk ell s ξ i‖ ≤ η) :
    ∃ J : WriteSpace (N n k+n) ≃L[ℝ] WriteSpace (N n k+n),
      J.symm.toContinuousLinearMap = sparseInverse ξ₀ (endpointRows hk ell s) ∧
      ‖J.symm.toContinuousLinearMap‖ ≤ 2*(n+1:ℝ)*Real.sqrt (N n k+n:ℕ) := by
  obtain ⟨J,he,hb⟩ := jointJacobian ξ₀ _ (by norm_num : (0:ℝ)≤2)
    (endpointRows_bound hk ell s hne hη) hη₀ hsmall (endpointRows_near hk ell s hne)
  exact ⟨J,he,hb.trans_eq (by ring)⟩

end PredictiveMemory.LowerFamily.PulseLift
