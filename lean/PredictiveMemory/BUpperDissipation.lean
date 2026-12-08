import PredictiveMemory.FiniteOrders
import PredictiveMemory.LowerPulseFlow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! The real dissipativity inequality underlying the chord's complex
continuation estimate. It is derived from the contraction of the actual
normalized flow, including initial states on the cube boundary. -/

noncomputable section
open Set Filter MeasureTheory Real Metric
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

def constantSignal {m : ℕ} (v : Control m) : RawInput m :=
  ⟨fun _ => v,measurable_const⟩

theorem constant_velocity {n m : ℕ} (U : NormalizedUnit n m) (v : Control m)
    (x : State n) (hx : x ∈ cube n) :
    HasDerivWithinAt (U.trajectory x hx (inputOf (constantSignal v)))
      (U.field x v) (Icc (0:ℝ) 1) 0 := by
  let u := inputOf (constantSignal v)
  let X := U.trajectory x hx u
  have hp : ContinuousOn X (Icc 0 1) :=
    Replay.solves_continuousOn (U.solves x hx u (1:ℝ≥0))
  let clip := projIcc (0:ℝ) 1 zero_le_one
  let G (t : ℝ) := U.field (Upper.project (X (clip t))).val v
  have hcx : Continuous (fun t => X (clip t)) :=
    (continuousOn_iff_continuous_restrict.mp hp).comp continuous_projIcc
  have hG : Continuous G := U.clamped_regular.continuous.comp (hcx.prodMk continuous_const)
  have same (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : G t = U.field (X t) v := by
    have hK := U.invariant u X ⟨t,ht.1⟩ (by simpa only [X,U.initial] using hx) (U.solves x hx u _)
    simp [G,clip,projIcc_of_mem _ ht,show Upper.project (X t) = ⟨X t,hK⟩ from Upper.project_fix ⟨_,hK⟩]
  have hzero := same 0 (by simp)
  have hX : X 0 = x := U.initial .. 
  rw [hX] at hzero
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : X t = x + ∫ s in (0:ℝ)..t, G s := by
    rw [← hX]
    apply (LowerPulse.raw_increment (w:=constantSignal v) (U.solves x hx u) le_rfl ht.1).2.trans
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact (same s ⟨hs.1,hs.2.trans ht.2⟩).symm
  have hd := ((intervalIntegral.integral_hasDerivAt_right (a:=0) (b:=0)
    (hG.intervalIntegrable _ _) (hG.stronglyMeasurableAtFilter volume _) hG.continuousAt).const_add x).hasDerivWithinAt (s:=Icc (0:ℝ) 1)
  rw [hzero] at hd
  exact hd.congr he (he 0 (by simp))

/-- Frozen real input fields satisfy the Euclidean one-sided Lipschitz
inequality on the entire cube. The coefficient 1/2 comes from the
normalized contraction exponent. -/
theorem real_dissipation {n m : ℕ} (U : NormalizedUnit n m) (v : Control m)
    (x y : State n) (hx : x ∈ cube n) (hy : y ∈ cube n) :
    2 * ∑ i, (x i-y i) * (U.field x v i-U.field y v i) ≤ - ∑ i, (x i-y i)^2 := by
  let u := inputOf (constantSignal v)
  let X := U.trajectory x hx u
  let Y := U.trajectory y hy u
  let E (t : ℝ) := ∑ i, (X t i-Y t i)^2
  have hX : X 0=x := U.initial ..
  have hY : Y 0=y := U.initial ..
  have henergy : HasDerivWithinAt E (2 * ∑ i, (x i-y i)*(U.field x v i-U.field y v i))
      (Icc (0:ℝ) 1) 0 := by
    rw [Finset.mul_sum]
    apply HasDerivWithinAt.fun_sum
    intro i _
    have hxi : HasDerivWithinAt (fun t => X t i) (U.field x v i) _ 0 :=
      hasDerivWithinAt_pi.mp (constant_velocity U v x hx) i
    have hyi : HasDerivWithinAt (fun t => Y t i) (U.field y v i) _ 0 :=
      hasDerivWithinAt_pi.mp (constant_velocity U v y hy) i
    convert (hxi.sub hyi).pow 2 using 1
    simp [hX,hY]
    ring
  have monot : AntitoneOn (fun t => exp t * E t) (Icc (0:ℝ) 1) := by
    intro s hs t ht hst
    have h := U.contracts u X Y ⟨s,hs.1⟩ ⟨t,ht.1⟩ hst (hX ▸ hx) (hY ▸ hy) (U.solves _ _ _ _) (U.solves _ _ _ _)
    change euclideanDist (X t) (Y t) ≤ exp (-(t-s)/2)*euclideanDist (X s) (Y s) at h
    have hsquare (z : ℝ) : euclideanDist (X z) (Y z)^2 = E z :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hsq := pow_le_pow_left₀ (show 0 ≤ euclideanDist (X t) (Y t) from Real.sqrt_nonneg _) h 2
    rw [mul_pow, hsquare, hsquare] at hsq
    have hex : exp t * exp (-(t-s)/2)^2 = exp s := by
      rw [sq,← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    exact (mul_le_mul_of_nonneg_left hsq (exp_pos t).le).trans_eq (by rw [← mul_assoc,hex])
  have hd := (Real.hasDerivAt_exp (0:ℝ)).hasDerivWithinAt.mul henergy
  have hle := monot.derivWithin_nonpos (x:=0)
  change derivWithin (Real.exp * E) _ _ ≤ 0 at hle
  rw [hd.derivWithin (uniqueDiffOn_Icc_zero_one _ (by simp))] at hle
  simp only [Real.exp_zero,one_mul,E,hX,hY] at hle
  linarith

private theorem normalized_differentiable {n : ℕ} {f : State n → ℝ}
    (hf : HasNormalizedExtension f) {x : State n} (hx : x ∈ interior (cube n)) : DifferentiableAt ℝ f x := by
  obtain ⟨F,hh,_,hreal⟩ := hf
  let lift : State n →L[ℝ] (Fin n → ℂ) :=
    ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
  have ht : tube n ∈ 𝓝 (lift x) :=
    mem_of_superset (ball_mem_nhds _ (by norm_num : (0:ℝ)<1/4)) (fun _ hz =>
      Upper.ball_subset_tube (interior_subset hx) hz)
  have h := Complex.reCLM.differentiableAt.comp x
    (((hh.differentiableAt ht).restrictScalars ℝ).comp x lift.differentiableAt)
  apply h.congr_of_eventuallyEq
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
  exact (congrArg Complex.re (hreal y hy)).symm

/-- The real quadratic-form bound for the Jacobian of a frozen input
field on the cube interior, with differentiability of the physical field
proved from its normalized extension. -/
theorem real_jacobian_dissipation {n m : ℕ} (U : NormalizedUnit n m) (v : Control m)
    {x : State n} (hx : x ∈ interior (cube n)) (w : State n) :
    DifferentiableAt ℝ (fun y => U.field y v) x ∧
    2 * ∑ i, w i * (fderiv ℝ (fun y => U.field y v) x w) i ≤ -∑ i, (w i)^2 := by
  let F (y : State n) := U.field y v
  have hF : DifferentiableAt ℝ F x := by
    apply differentiableAt_pi.mpr
    intro i
    change DifferentiableAt ℝ (fun y => U.drift y i + ∑ j, v.val j * U.actuator j y i) x
    exact (normalized_differentiable (U.drift_holo i) hx).add
      (DifferentiableAt.fun_sum fun j _ => (normalized_differentiable (U.actuator_holo j i) hx).const_mul _)
  refine ⟨hF,?_⟩
  let line (t : ℝ) := x+t • w
  have hdline : HasDerivAt line w 0 := by
    simpa [line] using (((hasDerivAt_id (0:ℝ)).smul_const w).const_add x)
  have hline : line 0 = x := by simp [line]
  have atLine : HasFDerivAt F (fderiv ℝ F x) (line 0) := hline.symm ▸ hF.hasFDerivAt
  have hdF := atLine.comp_hasDerivAt 0 hdline
  let S := line ⁻¹' cube n
  have hopen : S ∈ 𝓝 0 := by
    apply hdline.continuousAt.preimage_mem_nhds
    rw [hline]; exact mem_interior_iff_mem_nhds.mp hx
  let E := ∑ i, (w i)^2
  let g (t : ℝ) := ∑ i, w i*F (line t) i + t*(E/2)
  have hg : HasDerivAt g ((∑ i, w i*(fderiv ℝ F x w) i)+E/2) 0 := by
    apply HasDerivAt.add
    · exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp hdF i).const_mul _
    · simpa using (hasDerivAt_id (0:ℝ)).mul_const (E/2)
  have hmono : AntitoneOn g S := by
    intro s hs t ht hst
    rcases hst.eq_or_lt with rfl | hlt
    · rfl
    have h := real_dissipation U v (line t) (line s) ht hs
    have hΔ (i : Fin n) : line t i-line s i=(t-s)*w i := by dsimp [line]; ring
    simp only [hΔ,mul_assoc,mul_pow,← Finset.mul_sum] at h
    have hdot : ∑ i,w i*(U.field (line t) v i - U.field (line s) v i) =
        (∑ i,w i*F (line t) i) - ∑ i,w i*F (line s) i := by simp [F,mul_sub,Finset.sum_sub_distrib]
    rw [hdot] at h
    change 2*((t-s)*_) ≤ -((t-s)^2*E) at h
    have hstep : 2*((∑ i,w i*F (line t) i) - ∑ i,w i*F (line s) i) ≤ -(t-s)*E := by
      apply (le_of_mul_le_mul_left _ (sub_pos.mpr hlt))
      linarith only [show (t-s)*(2*((∑ i,w i*F (line t) i) - ∑ i,w i*F (line s) i)) ≤
        (t-s)*(-(t-s)*E) from by convert h using 1 <;> ring]
    dsimp only [g]
    linarith
  have hle := hmono.derivWithin_nonpos (x:=0)
  rw [derivWithin_of_mem_nhds hopen,hg.deriv] at hle
  change 2 * (∑ i, w i * (fderiv ℝ F x w) i) ≤ -E
  linarith

end PredictiveMemory.Cubic
