import PredictiveMemory.LowerWriteFrame
import PredictiveMemory.LowerWriteAverages

/-! Passage from finite forward programs and the differential equations on
their reserved slots to a single physical writable ball. -/
noncomputable section
open Set Metric Matrix Filter MeasureTheory
open scoped NNReal
namespace PredictiveMemory.LowerFamily
open LowerPulse

/-- Differential estimates for one fixed, amplitude-controlled schedule.
The columns refer to the actual averages of the pullback field, and reach
refers to the same scalar input with the same switching times. -/
structure ScheduleCalculus {n k : ℕ} (hk : 0<k) (ell : ℝ≥0) (s : WritingSchedule)
    {ρ : ℝ} (hρ : ρ≤1) (ws : List (State (N n k+n))) (D L : ℝ) where
  F : WriteSpace s.length → WriteSpace (N n k+n)
  G : WriteSpace s.length → WriteSpace s.length →L[ℝ] WriteSpace (N n k+n)
  Hess : WriteSpace s.length → WriteSpace s.length →L[ℝ] (WriteSpace s.length →L[ℝ] WriteSpace (N n k+n))
  reach : ∀ (a : Amplitudes s.length ρ) ξ,
    LowerPulse.reached (unit hk ξ) (schedulePast hρ ell s a) = jointLocal (F a.val).ofLp ξ
  differential : ∀ x∈closedBall (0 : WriteSpace s.length) ρ, HasFDerivWithinAt F (G x) (closedBall 0 ρ) x
  derivative : ∀ x∈closedBall (0 : WriteSpace s.length) ρ, HasFDerivWithinAt G (Hess x) (closedBall 0 ρ) x
  hessian_bound : ∀ x∈closedBall (0 : WriteSpace s.length) ρ, ‖Hess x‖ ≤ L
  jacobian : WriteSpace (N n k+n) ≃L[ℝ] WriteSpace (N n k+n)
  inverse_bound : ‖jacobian.symm.toContinuousLinearMap‖ ≤ D
  row_count : ws.length = s.length
  column : ∀ i : Fin ws.length, G 0 (EuclideanSpace.single (i.cast row_count) 1) =
    (ell:ℝ) • jacobian (WithLp.toLp 2 (ws.get i))

theorem ScheduleCalculus.writable {n k : ℕ} {hk : 0<k} {ell : ℝ≥0} (hell : 0<ell)
    {s : WritingSchedule} {ρ R η D L level : ℝ} {hρ : ρ≤1} {ws : List (State (N n k+n))}
    (H : ScheduleCalculus hk ell s hρ ws D L) (ht : scheduleDuration ell s ≤ 1)
    (hl : 0<level) (hD : 0<D) (hL : 0≤L) (hρ0 : 0≤ρ) (hR0 : 0≤R)
    (frame : ∀a : State (N n k+n), a ⬝ᵥ a=1 → level≤writingEnergy a ws)
    (hR : (1/((ell:ℝ)*Real.sqrt level/D))*R ≤ ρ/2)
    (hHess : (1/((ell:ℝ)*Real.sqrt level/D))*(L*ρ) ≤ 1/2)
    (hnear : ‖(H.F 0).ofLp‖ + R ≤ η) : Nonempty (WritableBall n k hk R η) := by
  let σ : ℝ := ell*Real.sqrt level/D
  have hσ : 0<σ := by dsimp [σ]; positivity
  obtain ⟨K,hK,hbound⟩ := rightInverse_of_adjoint_lower (H.G 0) hσ
    (writing_adjoint_lower ws H.row_count _ H.jacobian hell hl hD H.inverse_bound H.column frame)
  obtain ⟨sectionMap,he,hlip⟩ := endpoint_section_of_hessian H.F H.G H.Hess K hK hρ0 hL
    ((mul_le_mul_of_nonneg_right hbound hR0).trans hR)
    ((mul_le_mul_of_nonneg_right hbound (mul_nonneg hL hρ0)).trans hHess)
    H.differential H.derivative H.hessian_bound
  exact ⟨writable_of_section hk ell s ht hρ H.F H.reach sectionMap he hlip (by positivity) hnear⟩

/-- The writer tests only schedules inside the aggregate time budget. The
oracle returns a pointwise endpoint test; the reserve ODE bounds turn it
into the finite Gram matrix and the resulting nonlinear reaching map. -/
theorem writable_of_forward_tests {n k : ℕ} (hk : 0<k) (ell gainTime : ℝ≥0) (hell : 0<ell)
    {κ C Lprobe D L ρ R η : ℝ} (hκ : 0<κ) (hD : 0<D) (hL : 0≤L)
    (hρ : ρ≤1) (hρ0 : 0≤ρ) (hR0 : 0≤R)
    (W : WritingSchedule → SignedProgram → ℝ → Joint n k)
    (hreserve : Real.sqrt (N n k+n)*(Lprobe*ell) ≤ κ/2)
    (htime : (testBudget (N n k+n) (κ^2/16) ((N n k+n:ℕ)*C^2) : ℝ≥0)*(gainTime+ell) ≤ 1)
    (probe : ∀ s : WritingSchedule, s.length<testBudget (N n k+n) (κ^2/16) ((N n k+n:ℕ)*C^2) →
      scheduleDuration ell s ≤ s.length*(gainTime+ell) →
      ∀ a : State (N n k+n), a ⬝ᵥ a=1 → ∃ p : SignedProgram,
        programDuration p ≤ gainTime ∧ κ ≤ |a ⬝ᵥ W s p 0| ∧
        (∀i, IntervalIntegrable (fun t => W s p t i) volume 0 ell) ∧
        (∀ t∈Icc (0:ℝ) ell, ∀ i, |W s p t i| ≤ C) ∧
        (∀ t∈Icc (0:ℝ) ell, ∀ i, |W s p t i-W s p 0 i| ≤ Lprobe*ell))
    (calcData : ∀ s : WritingSchedule, s.length≤testBudget (N n k+n) (κ^2/16) ((N n k+n:ℕ)*C^2) →
      scheduleDuration ell s ≤ s.length*(gainTime+ell) →
      ∃ H : ScheduleCalculus hk ell s hρ (frameRows (fun s p => slotAverage ell (W s p)) s) D L,
        ‖(H.F 0).ofLp‖ + R ≤ η)
    (hR : (1/((ell:ℝ)*Real.sqrt (κ^2/16)/D))*R ≤ ρ/2)
    (hHess : (1/((ell:ℝ)*Real.sqrt (κ^2/16)/D))*(L*ρ) ≤ 1/2) :
    Nonempty (WritableBall n k hk R η) := by
  have hM : 0<N n k+n := Nat.add_pos_left (Fintype.card_pos) _
  let rows := fun s p => slotAverage ell (W s p)
  obtain ⟨s, hs,ht,hframe⟩ := fixed_writing_schedule (M:=N n k+n) (level:=κ^2/16)
    (B:=(N n k+n:ℕ)*C^2) (by positivity) hM (by positivity) ell gainTime rows (by
      intro s hs ht a ha
      obtain ⟨p,hp,hgain,hi,hb,hd⟩ := probe s hs ht a ha
      exact ⟨p,hp,average_row hell (W s p) a ha hκ hi hb hd hgain (by simpa using hreserve)⟩)
  obtain ⟨H,hnear⟩ := calcData s hs ht
  apply H.writable hell (ht.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)).trans htime))
    (by positivity) hD hL hρ0 hR0 hframe hR hHess hnear

end PredictiveMemory.LowerFamily
