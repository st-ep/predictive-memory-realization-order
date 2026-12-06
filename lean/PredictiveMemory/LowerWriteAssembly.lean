import PredictiveMemory.LowerWritePaths
import PredictiveMemory.LowerWriteSelected
import PredictiveMemory.LowerPulseWriterReach

/-! All constants and radii for the physical writer share a single
chronological endpoint map, including its Jacobian, Hessian and interpreter. -/
noncomputable section
open Set Metric Matrix MeasureTheory
open scoped NNReal
namespace PredictiveMemory.LowerFamily.PulseLift
open LowerPulse

def transported (n k : ℕ) {hk : 0<k} (ξ₀ : Units n k) (ell : ℝ≥0) (s : WritingSchedule)
    (W : ∀ ξ : Units n k, LocalWriter ξ (writeCells ell s)) : Prop :=
  ∀ (j : Fin s.length) (a : Fin (N n k+n)),
    sparseInverse ξ₀ (endpointRows hk ell s)
      (fderiv ℝ (realWriter W) 0 (EuclideanSpace.single j 1)) a =
      (ell:ℝ)*((frameRows (actualRows hk ξ₀ ell) s)[j.val]'(by rw [frameRows_length]; exact j.isLt)) a

theorem writable_with_columns {n k : ℕ} (hk : 0<k) (ξ₀ : Units n k) {η κ signal : ℝ} {g : ℝ≥0}
    (S : AccessScales n k η κ g signal) (hη : 0<η) (hκ : 0<κ) (oracle : WritingOracle hk ξ₀ η κ g)
    (cols : ∀ (s : WritingSchedule) (W : ∀ ξ : Units n k, LocalWriter ξ (writeCells S.ell s)),
      (scheduleDuration S.ell s:ℝ)<timeRadius n → (scheduleDuration S.ell s:ℝ)*size n<1/4 →
      transported n k (hk:=hk) ξ₀ S.ell s W) : Nonempty (WritableBall n k hk S.R η) := by
  obtain ⟨s,ht,hframe⟩ := chosen_schedule hk ξ₀ S hη hκ oracle
  let cs := writeCells S.ell s
  let dur := scheduleDuration S.ell s
  have ht' : (dur:ℝ) ≤ (writerBudget n k κ:ℝ)*((g:ℝ)+S.ell) := by exact_mod_cast ht
  have hT := S.total
  have ht₀ : (dur:ℝ)≤1/100 := ht'.trans hT.1
  have htδ : (dur:ℝ)<timeRadius n := ht'.trans_lt hT.2.1
  have hnear : (dur:ℝ)*size n ≤ η/2 := (mul_le_mul_of_nonneg_right ht' (size_pos n).le).trans (by linarith [hT.2.2])
  have htS : (dur:ℝ)*size n < 1/4 := by linarith [S.tiny]
  have hsum : (∑ i, (cellDuration cs i:ℝ)) = dur := by rw [writeCell_time,cells_duration]
  let W := fun ξ : Units n k => localWriter hk ξ cs (hsum.trans_le ht₀)
  have hF {a : WriteSpace s.length} (ha : ‖a‖<1/4) := realWriter_hessian W ha
  let ws := frameRows (actualRows hk ξ₀ S.ell) s
  have hlen : ws.length=s.length := frameRows_length _ _
  have hz (ξ : Units n k) (i : Fin (n+1)) : ‖baselineState hk S.ell s ξ i‖≤η := by
    apply (from_zero_bound (n:=n) hk ξ i (baselineEvents S.ell s) (T:=dur) (by rw [events_time]) htδ htS).1.trans
    linarith
  obtain ⟨J,hJ,hJb⟩ := endpointJacobian hk ξ₀ S.ell s hη.le (by linarith [S.tiny])
    S.rows_near hz
  let D := 2*(n+1:ℝ)*Real.sqrt (N n k+n:ℕ)
  let L := 32*Real.sqrt (N n k+n:ℕ)
  have hM : 0<N n k+n := Nat.add_pos_left Fintype.card_pos _
  have hρ : S.ρ<1 := lt_of_le_of_lt S.hρ' (by norm_num)
  have hb (a : WriteSpace s.length) (ha : a∈closedBall 0 S.ρ) : ‖a‖<1/4 :=
    (mem_closedBall_zero_iff.mp ha).trans_lt (lt_of_le_of_lt S.hρ' (by norm_num))
  let C : ScheduleCalculus hk S.ell s hρ.le ws D L := {
    F := realWriter W
    G := fderiv ℝ (realWriter W)
    Hess := fderiv ℝ (fderiv ℝ (realWriter W))
    reach := realWriter_reach hk S.ell s W hρ htδ (by change (dur:ℝ)*size n<_; linarith)
    differential := fun a ha => (hF (hb a ha)).1.hasFDerivAt.hasFDerivWithinAt
    derivative := fun a ha => (hF (hb a ha)).2.1.hasFDerivAt.hasFDerivWithinAt
    hessian_bound := by
      intro a ha
      apply (hF (hb a ha)).2.2.trans
      dsimp [L]; push_cast; linarith [Real.sqrt_nonneg ((N n k:ℝ)+n)]
    jacobian := J
    inverse_bound := hJb
    row_count := hlen
    column := by
      intro j
      apply J.symm.injective
      rw [map_smul,J.symm_apply_apply]
      change J.symm.toContinuousLinearMap _ = _
      rw [hJ]
      ext a
      exact cols s W htδ htS (j.cast hlen) a }
  have hD : 0<D := by dsimp [D]; positivity
  have hr := S.right_inverse
  have h₀ := realWriter_near hk W (a:=0) (by simp)
  rw [hsum] at h₀
  apply C.writable S.ell_pos (show dur≤1 from NNReal.coe_le_coe.mp (by change (dur:ℝ)≤1; linarith))
    (by positivity) hD (by dsimp [L]; positivity) S.hρ.le S.hR.le hframe
  · simpa only [one_div,D,Nat.cast_add] using hr.1
  · simpa only [one_div,D,L,Nat.cast_add] using hr.2
  · change ‖((realWriter W) 0).ofLp‖+S.R≤η
    have hs : (5:ℝ) ≤ size n := by unfold size; linarith [Nat.cast_nonneg (α:=ℝ) n]
    linarith [mul_le_mul_of_nonneg_left hs dur.coe_nonneg,S.fit]

end PredictiveMemory.LowerFamily.PulseLift
