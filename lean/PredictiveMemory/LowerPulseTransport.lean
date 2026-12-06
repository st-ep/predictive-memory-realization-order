import PredictiveMemory.LowerPulseVariation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Time differentiation of the scheduled variational integral and transport by
the inverse Jacobian. Each reserved interval contributes its averaged column. -/

noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology NNReal
namespace PredictiveMemory.LowerPulse

def pathAt {n : ℕ} (v : PathState n) (s : ℝ) : Fin n → ℂ := pathValue v (timeClip s)

theorem continuous_pathAt {n : ℕ} (v : PathState n) : Continuous (pathAt v) :=
  continuous_pi fun i => (v i).continuous.comp continuous_projIcc

theorem primitive_derivative (v : ComplexPath) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    HasDerivWithinAt (fun s => primitive v (timeClip s)) (v (timeClip t)) (Ici t) t := by
  have hc := v.continuous.comp (continuous_projIcc (h:=zero_le_one))
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (a:=0) (b:=t))
    (hc.stronglyMeasurableAtFilter volume _) hc.continuousAt
  apply h.hasDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [Icc_mem_nhdsGE_of_mem ht] with s hs
    simp [primitive,timeClip,projIcc_of_mem _ hs]
  · simp [primitive,timeClip,projIcc_of_mem _ (Ico_subset_Icc_self ht)]

theorem schedule_time_derivative {n j : ℕ} (τ : Fin j → ℝ≥0) (v : SchedulePath n j)
    (i : Fin j) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    HasDerivWithinAt (pathAt (scheduleIntegral n τ v i)) ((τ i : ℝ) • pathAt (v i) t) (Ici t) t := by
  apply hasDerivWithinAt_pi.mpr; intro l
  let g (k : Fin j) (s : ℝ) : ℂ := ((τ k : ℝ) : ℂ) * slotPrimitive n i k v l (timeClip s)
  have hg (k : Fin j) : HasDerivWithinAt (g k)
      (if k=i then ((τ k : ℝ):ℂ)*v k l (timeClip t) else 0) (Ici t) t := by
    by_cases h : k=i
    · subst k; simpa [g,slotPrimitive,volterra,integratePath,smul_eq_mul] using
        (primitive_derivative (v i l) ht).const_mul ((τ i:ℝ):ℂ)
    · by_cases h' : k < i
      · simpa [g,slotPrimitive,h,h',constantPath] using
          (hasDerivWithinAt_const (x:=t) (s:=Ici t)
            (((τ k:ℝ):ℂ) * terminal n (integratePath n (v k)) l))
      · simpa [g,slotPrimitive,h,h'] using (hasDerivWithinAt_const (x:=t) (s:=Ici t) (0:ℂ))
  have h := HasDerivWithinAt.fun_sum (u:=Finset.univ) (fun k _ => hg k)
  have e (s : ℝ) : pathAt (scheduleIntegral n τ v i) s l = ∑ k, g k s := by
    dsimp only [pathAt,pathValue,scheduleIntegral,ContinuousLinearMap.pi_apply]
    rw [ContinuousLinearMap.sum_apply]
    simp [g,Finset.sum_apply,ContinuousMap.sum_apply]
  simp_rw [e]
  simpa only [Finset.sum_ite_eq',Finset.mem_univ,if_true,Pi.smul_apply,Complex.real_smul,
    smul_eq_mul,pathAt,pathValue] using h

/-- Each scalar-amplitude direction satisfies the actual time-wise inhomogeneous
ODE on the closed-open unit interval for its slot, including the initial point. -/
theorem slot_variational_derivative {n j : ℕ} (A B : Fin j → Fin n → MvPolynomial (Fin n) ℝ)
    (τ : Fin j → ℝ≥0) (u a : Fin j → ℂ) (Y V : SchedulePath n j) (v₀ : Fin n → ℂ)
    (H : V = (fun _ => constantPath n v₀) + scheduleIntegral n τ (linearizedVelocity A B u a Y V))
    (i : Fin j) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    HasDerivWithinAt (pathAt (V i)) ((τ i:ℝ) •
      (fderiv ℂ (physicalVelocity A B u i) (pathAt (Y i) t) (pathAt (V i) t) +
        a i • fieldValue (B i) (pathAt (Y i) t))) (Ici t) t := by
  let W := linearizedVelocity A B u a Y V
  have h := (schedule_time_derivative τ W i ht).const_add v₀
  have ev : pathAt (W i) t = _ := linearizedVelocity_value A B u a Y V i (timeClip t)
  rw [ev] at h
  have e : pathAt (V i) = fun s => v₀ + pathAt (scheduleIntegral n τ W i) s := by
    have eq' := congrFun H i; funext s; exact congrArg (fun y => pathAt y s) eq'
  exact h.congr (fun s _ => congrFun e s) (congrFun e t)

/-- Multiplying the first variation by the inverse Jacobian cancels its
homogeneous part. Integrating gives the slot's exact averaged transported column. -/
theorem transport_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : ℝ → E →L[ℝ] E) (Z : ℝ → E →L[ℝ] E) (V B : ℝ → E) (c : ℝ)
    (hZc : ContinuousOn Z (Icc (0:ℝ) 1)) (hVc : ContinuousOn V (Icc (0:ℝ) 1))
    (hBc : ContinuousOn B (Icc (0:ℝ) 1))
    (hZ : ∀ t ∈ Ico (0:ℝ) 1, HasDerivWithinAt Z (-(Z t).comp (A t)) (Ici t) t)
    (hV : ∀ t ∈ Ico (0:ℝ) 1, HasDerivWithinAt V (A t (V t) + c • B t) (Ici t) t) :
    Z 1 (V 1) - Z 0 (V 0) = c • ∫ t in (0:ℝ)..1, Z t (B t) := by
  have hc := hZc.clm_apply hBc
  rw [← intervalIntegral.integral_smul]
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right (f:=fun t => Z t (V t))
  · simpa only [uIcc_of_le zero_le_one] using hZc.clm_apply hVc
  · intro t ht
    have ht' : t ∈ Ico (0:ℝ) 1 := by simpa using (show t ∈ Ico (min (0:ℝ) 1) (max (0:ℝ) 1) from Ioo_subset_Ico_self ht)
    have hd := (hZ t ht').clm_apply (hV t ht')
    simp only [ContinuousLinearMap.neg_apply,ContinuousLinearMap.comp_apply,map_add,map_smul,neg_add_cancel_left] at hd
    exact hd.mono Ioi_subset_Ici_self
  · exact (continuousOn_const.smul hc).intervalIntegrable_of_Icc zero_le_one

/-- Exact change of the transported tangent vector across every interval in the
schedule. The cut values express continuity at switches and identify the
physical Jacobian action even when a slot has zero duration. -/
theorem transport_schedule {j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A Z : Fin j → ℝ → E →L[ℝ] E) (V B : Fin j → ℝ → E) (c : Fin j → ℝ)
    (cut : Fin (j+1) → E)
    (hcZ : ∀ i, ContinuousOn (Z i) (Icc (0:ℝ) 1)) (hcV : ∀ i, ContinuousOn (V i) (Icc (0:ℝ) 1))
    (hcB : ∀ i, ContinuousOn (B i) (Icc (0:ℝ) 1))
    (hZ : ∀ i t, t ∈ Ico (0:ℝ) 1 → HasDerivWithinAt (Z i) (-(Z i t).comp (A i t)) (Ici t) t)
    (hV : ∀ i t, t ∈ Ico (0:ℝ) 1 → HasDerivWithinAt (V i) (A i t (V i t) + c i • B i t) (Ici t) t)
    (hstart : ∀ i, Z i 0 (V i 0) = cut i.castSucc) (hstop : ∀ i, Z i 1 (V i 1) = cut i.succ) :
    cut (Fin.last j) - cut 0 = ∑ i, c i • ∫ t in (0:ℝ)..1, Z i t (B i t) := by
  have h (i : Fin j) := transport_interval (A i) (Z i) (V i) (B i) (c i)
    (hcZ i) (hcV i) (hcB i) (hZ i) (hV i)
  simp_rw [← h,hstart,hstop,Finset.sum_sub_distrib]
  have h₁ := Fin.sum_univ_succ cut
  have h₂ := Fin.sum_univ_castSucc cut
  calc
    _ = ((∑ i : Fin j, cut i.castSucc) + cut (Fin.last j)) - (∑ i : Fin j, cut i.castSucc) - cut 0 := by abel
    _ = _ := by rw [← h₂,h₁]; abel

/-- A single reserved amplitude gives one endpoint derivative column. All fixed
pulses and unperturbed slots contribute zero forcing. -/
theorem transported_column {j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E ≃L[ℝ] E) (v : E) (w : Fin j → E) (i : Fin j) (ell : ℝ)
    (h : T.symm v = ∑ k, (if k=i then ell else 0) • w k) : v = ell • T (w i) := by
  have e : T.symm v = ell • w i := by
    classical
    simpa only [ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true] using h
  simpa using congrArg T e

end PredictiveMemory.LowerPulse
