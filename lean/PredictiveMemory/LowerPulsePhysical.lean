import PredictiveMemory.LowerPulseTransport
import PredictiveMemory.LowerPulseFlow
import PredictiveMemory.EndpointEstimates

/-! Comparison of complex pulse charts with genuine histories of normalized
units. The raw control only needs to be constant almost everywhere on the slot. -/

noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology NNReal
namespace PredictiveMemory.LowerPulse

def complexify (n : ℕ) : State n →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

def physicalPath {n : ℕ} {a d : ℝ} (Y : ℝ → State n)
    (hc : ContinuousOn Y (Icc a (a+d))) (hd : 0 ≤ d) : PathState n := fun i =>
  ⟨fun t => ((Y (a+d*t.val) i : ℝ) : ℂ), by
    apply Complex.continuous_ofReal.comp
    apply (continuous_apply i).comp
    apply hc.comp_continuous (f:=fun t : PulseTime => a+d*t.val) (by fun_prop)
    intro t; constructor <;> nlinarith only [hd,t.property.1,t.property.2,mul_nonneg hd t.property.1,
      mul_nonneg hd (sub_nonneg.mpr t.property.2)]⟩

theorem raw_slot_integral {n m : ℕ} {F : State n → Control m → State n} (Q : Fin n → MvPolynomial (Fin n) ℝ)
    (w : RawInput m) (Y : ℝ → State n) (hY : Solves F (inputOf w) Y) (a d : ℝ≥0)
    (c : Control m) (hw : w.val =ᵐ[volume.restrict (Icc (a:ℝ) (a+d))] fun _ => c)
    (hQ : ∀ y, complexify n (F y c) = fieldValue Q (complexify n y))
    (hc : ContinuousOn Y (Icc (a:ℝ) (a+d))) (i : Fin n) (t : PulseTime) :
    let p := physicalPath Y hc d.2
    p i t = (complexify n (Y a)) i + ((d:ℝ):ℂ) *
      ∫ s in (0:ℝ)..t.val, fieldValue Q (pathValue p (timeClip s)) i := by
  let p := physicalPath Y hc d.2
  let b : ℝ := a + d*t.val
  have hab : (a:ℝ) ≤ b := le_add_of_nonneg_right (mul_nonneg d.2 t.property.1)
  have hbe : b ≤ (a:ℝ)+d := add_le_add (le_refl (a:ℝ)) (mul_le_of_le_one_right (show 0 ≤ (d:ℝ) from d.2) t.property.2)
  let f := fun t => F (Y t) (w.val t)
  have hh := raw_increment hY a.2 hab
  have hI := hh.1
  let L := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℂ) i).comp (complexify n)
  have h := congrArg (fun v => L v) hh.2
  simp only [map_add,← L.intervalIntegral_comp_comm hI] at h
  let g := fun t => fieldValue Q (complexify n (Y t)) i
  have eg : (∫ t in (a:ℝ)..b, L (f t)) = ∫ t in (a:ℝ)..b, g t := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hab]
    have H := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hbe)) hw
    filter_upwards [H] with t he
    change complexify n (F (Y t) (w.val t)) i = _
    rw [he]; exact congrFun (hQ (Y t)) i
  have es : (∫ s in (0:ℝ)..t.val, fieldValue Q (pathValue p (timeClip s)) i) =
      ∫ s in (0:ℝ)..t.val, g (a+d*s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.property.1] at hs
    have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1,hs.2.trans t.property.2⟩
    change fieldValue Q (pathValue p (timeClip s)) i = g _
    rw [show timeClip s = ⟨s,hs'⟩ from projIcc_of_mem _ hs']
    rfl
  change L (Y b) = L (Y a) + ((d:ℝ):ℂ) * ∫ s in (0:ℝ)..t.val, fieldValue Q (pathValue p (timeClip s)) i
  rw [es,← Complex.real_smul,intervalIntegral.smul_integral_comp_add_mul]
  change L (Y b) = L (Y a) + ∫ t in (a:ℝ)+d*0..b, g t
  rw [mul_zero,add_zero,← eg]
  exact h

/-- Two polynomial pulse trajectories with the same starting state and duration
agree. Local compactness gives a Lipschitz bound on a ball containing both
trajectories, with no assumed uniform bound for data outside the pulse. -/
theorem polynomial_integral_unique {n : ℕ} (Q : Fin n → MvPolynomial (Fin n) ℝ) (d : ℂ)
    (x : Fin n → ℂ) (y z : PathState n)
    (H : ∀ v ∈ ({y,z} : Set (PathState n)), ∀ i (t : PulseTime), v i t = x i +
      d * ∫ s in (0:ℝ)..t.val, fieldValue Q (pathAt v s) i) : y=z := by
  let f := fun w => d • fieldValue Q w
  let r := max ‖y‖ ‖z‖
  have hd : ContDiffOn ℂ 1 f (closedBall 0 r) := by
    intro w _; exact (((analyticAt_const (v:=d) (x:=w)).smul (fieldValue_analytic Q w)).contDiffAt).contDiffWithinAt
  obtain ⟨K,hK⟩ := (hd.restrict_scalars ℝ).exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  have init (v : PathState n) (hv : v ∈ ({y,z}:Set _)) : pathAt v 0 = x := by
    ext i; simpa [pathAt,pathValue,timeClip] using H v hv i ⟨0,by simp⟩
  have deriv (v : PathState n) (hv : v ∈ ({y,z}:Set _)) (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      HasDerivWithinAt (pathAt v) (f (pathAt v t)) (Ici t) t := by
    apply hasDerivWithinAt_pi.mpr; intro i
    have hc : Continuous (fun s => fieldValue Q (pathAt v s) i) :=
      (continuous_apply i).comp ((continuous_iff_continuousAt.mpr (fun w => (fieldValue_analytic Q w).continuousAt)).comp (continuous_pathAt v))
    have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (a:=0) (b:=t))
      (hc.stronglyMeasurableAtFilter volume _) hc.continuousAt).const_mul d
    apply (h.const_add (x i)).hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [Icc_mem_nhdsGE_of_mem ht] with s hs
      simpa [pathAt,pathValue,timeClip,projIcc_of_mem _ hs] using H v hv i ⟨s,hs⟩
    · have ht' := Ico_subset_Icc_self ht
      simpa [pathAt,pathValue,timeClip,projIcc_of_mem _ ht'] using H v hv i ⟨t,ht'⟩
  have ey : y ∈ ({y,z} : Set _) := by simp
  have ez : z ∈ ({y,z} : Set _) := by simp
  have eq := ODE_solution_unique_of_mem_Icc_right (v:=fun _ => f) (s:=fun _ => closedBall 0 r)
    (fun _ _ => hK) (continuous_pathAt y).continuousOn (deriv y ey)
    (fun t _ => mem_closedBall_zero_iff.mpr ((norm_pathValue y (timeClip t)).trans (le_max_left ..)))
    (continuous_pathAt z).continuousOn (deriv z ez)
    (fun t _ => mem_closedBall_zero_iff.mpr ((norm_pathValue z (timeClip t)).trans (le_max_right ..)))
    ((init y ey).trans (init z ez).symm)
  ext i t
  simpa [pathAt,pathValue,timeClip,projIcc_of_mem _ t.property] using congrFun (eq t.property) i

theorem PulseChart.physical {n m : ℕ} {F : State n → Control m → State n}
    {Q : Fin n → MvPolynomial (Fin n) ℝ} {R δ M : ℝ} (C : PulseChart Q R δ M)
    (w : RawInput m) (Y : ℝ → State n) (hY : Solves F (inputOf w) Y) (a d : ℝ≥0)
    (c : Control m) (hw : w.val =ᵐ[volume.restrict (Icc (a:ℝ) (a+d))] fun _ => c)
    (hQ : ∀ y, complexify n (F y c) = fieldValue Q (complexify n y))
    (ht : (d:ℝ) < δ) (hx : ‖complexify n (Y a)‖ < R/2) :
    C.flow (((d:ℝ):ℂ),complexify n (Y a)) = complexify n (Y (a+d)) := by
  have hc : ContinuousOn Y (Icc (a:ℝ) (a+d)) :=
    (Replay.solves_continuousOn (hY (a+d))).mono (Icc_subset_Icc_left a.2)
  let p := physicalPath Y hc d.2
  have h := polynomial_integral_unique Q ((d:ℝ):ℂ) (complexify n (Y a)) (C.path (((d:ℝ):ℂ),complexify n (Y a))) p (by
    intro v hv i t
    rcases hv with rfl|hv
    · exact C.integral _ _ ((Complex.norm_of_nonneg d.2).trans_lt ht) hx i t
    · rw [mem_singleton_iff.mp hv]; exact raw_slot_integral Q w Y hY a d c hw hQ hc i t)
  ext i
  change C.path _ i ⟨1,by simp⟩ = _
  rw [h]; simp [p,physicalPath,complexify]

end PredictiveMemory.LowerPulse
