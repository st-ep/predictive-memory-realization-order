import PredictiveMemory.LowerPulsePhysical

/-! Fixed-switch Volterra solutions glue at their actual switch times. Each
restricted path is the polynomial chart with its own incoming state. -/

noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology NNReal
namespace PredictiveMemory.LowerPulse

def zeroTime : PulseTime := ⟨0,by simp⟩
def oneTime : PulseTime := ⟨1,by simp⟩

theorem scheduleIntegral_on_slot {n j : ℕ} (τ : Fin j → ℝ≥0) (W : SchedulePath n j) (i : Fin j)
    (l : Fin n) (t : PulseTime) :
    scheduleIntegral n τ W i l t = scheduleIntegral n τ W i l zeroTime +
      ((τ i:ℝ):ℂ) * ∫ s in (0:ℝ)..t.val, W i l (timeClip s) := by
  let U (k : Fin j) (s : PulseTime) := ((τ k:ℝ):ℂ) * slotPrimitive n i k W l s
  have e (s : PulseTime) : scheduleIntegral n τ W i l s = ∑ k, U k s := by
    change ((∑ k, ((τ k:ℝ):ℂ) • slotPrimitive n i k) W l) s = _
    rw [ContinuousLinearMap.sum_apply]; simp [U,Finset.sum_apply,ContinuousMap.sum_apply]
  have h (k : Fin j) : U k t - U k zeroTime = if k=i then
      ((τ k:ℝ):ℂ) * ∫ s in (0:ℝ)..t.val, W k l (timeClip s) else 0 := by
    by_cases hk : k=i
    · subst k; simp [U,slotPrimitive,integratePath,volterra,primitive,zeroTime]
    · by_cases hki : k < i <;> simp [U,slotPrimitive,hk,hki,constantPath]
  apply sub_eq_iff_eq_add'.mp
  rw [e,e,← Finset.sum_sub_distrib]; simp_rw [h]; simp

theorem scheduleIntegral_start {n j : ℕ} (τ : Fin (j+1) → ℝ≥0) (W : SchedulePath n (j+1)) :
    pathValue (scheduleIntegral n τ W 0) zeroTime = 0 := by
  ext l
  change ((∑ k, ((τ k:ℝ):ℂ) • slotPrimitive n 0 k) W l) zeroTime = _
  rw [ContinuousLinearMap.sum_apply]
  simp only [Finset.sum_apply,ContinuousMap.sum_apply,ContinuousLinearMap.smul_apply,Pi.smul_apply]
  apply Finset.sum_eq_zero; intro k _
  by_cases h : k=0
  · subst k; simp [slotPrimitive,integratePath,volterra,primitive,zeroTime]
  · simp [slotPrimitive,h]

theorem scheduleIntegral_switch {n j : ℕ} (τ : Fin (j+1) → ℝ≥0) (W : SchedulePath n (j+1)) (i : Fin j) :
    pathValue (scheduleIntegral n τ W i.castSucc) oneTime = pathValue (scheduleIntegral n τ W i.succ) zeroTime := by
  ext l
  change ((∑ k, ((τ k:ℝ):ℂ) • slotPrimitive n i.castSucc k) W l) oneTime =
    ((∑ k, ((τ k:ℝ):ℂ) • slotPrimitive n i.succ k) W l) zeroTime
  simp only [ContinuousLinearMap.sum_apply,Finset.sum_apply,ContinuousMap.sum_apply,ContinuousLinearMap.smul_apply,Pi.smul_apply]
  apply Finset.sum_congr rfl; intro k _
  have hi : i.castSucc.val = i.val := rfl
  have hs : i.succ.val = i.val+1 := rfl
  by_cases h₁ : k < i.castSucc
  · have h₂ : k < i.succ := by omega
    simp [slotPrimitive,h₁,h₂,constantPath]
  · by_cases h₂ : k=i.castSucc
    · subst k; simp [slotPrimitive,oneTime,terminal,constantPath]
    · by_cases h₃ : k=i.succ
      · subst k; simp [slotPrimitive,h₁,h₂,integratePath,volterra,primitive,zeroTime]
      · have h₄ : ¬k < i.succ := by omega
        simp [slotPrimitive,h₁,h₂,h₃,h₄]

/-- The chart identity for every slot holds on the complete schedule, even
when coefficients on other slots differ. -/
theorem schedule_slot_chart {n j : ℕ} (τ : Fin j → ℝ≥0) (Y W : SchedulePath n j) (x : Fin n → ℂ)
    (e : Y = (fun _ => constantPath n x) + scheduleIntegral n τ W)
    (i : Fin j) (Q : Fin n → MvPolynomial (Fin n) ℝ) {R δ M : ℝ} (C : PulseChart Q R δ M)
    (hv : ∀ s, pathValue (W i) s = fieldValue Q (pathValue (Y i) s))
    (hd : (τ i:ℝ)<δ) (hx : ‖pathValue (Y i) zeroTime‖ < R/2) :
    C.path (((τ i:ℝ):ℂ),pathValue (Y i) zeroTime) = Y i := by
  apply polynomial_integral_unique Q ((τ i:ℝ):ℂ) (pathValue (Y i) zeroTime)
  intro v h l t
  rcases h with rfl|h
  · exact C.integral _ _ ((Complex.norm_of_nonneg (τ i).2).trans_lt hd) hx l t
  · rw [mem_singleton_iff.mp h]
    have e' (s : PulseTime) : Y i l s = x l + scheduleIntegral n τ W i l s :=
      congrArg (fun y : SchedulePath n j => y i l s) e
    rw [e' t]; change _ = Y i l zeroTime + _
    rw [e' zeroTime,scheduleIntegral_on_slot τ W i l t,add_assoc]
    congr 3
    apply intervalIntegral.integral_congr; intro s _
    exact congrFun (hv (timeClip s)) l

end PredictiveMemory.LowerPulse
