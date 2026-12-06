import PredictiveMemory.LowerPulsePicard
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Topology.Order.ProjIcc

/-! A complex scalar pulse acts on paths by its concrete Picard integral.
Polynomial fields lift to analytic polynomial maps on the Banach algebra of paths. -/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology NNReal
namespace PredictiveMemory.LowerPulse

abbrev PulseTime := ↥(Set.Icc (0:ℝ) 1)
abbrev ComplexPath := C(PulseTime,ℂ)

def timeClip := projIcc (0:ℝ) 1 zero_le_one

def primitive (x : ComplexPath) : ComplexPath :=
  ⟨fun t => ∫ s in (0:ℝ)..t.val, x (timeClip s),
    (intervalIntegral.continuous_primitive ((x.continuous.comp continuous_projIcc).intervalIntegrable) 0).comp
      continuous_subtype_val⟩

theorem primitive_norm (x : ComplexPath) : ‖primitive x‖ ≤ ‖x‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro t
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=t.val)
    (fun s _ => x.norm_coe_le_norm (timeClip s))
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) (by simpa [abs_of_nonneg t.property.1] using t.property.2))

def volterra : ComplexPath →L[ℂ] ComplexPath :=
  LinearMap.mkContinuous
    { toFun := primitive
      map_add' := fun x y => by
        ext t
        exact intervalIntegral.integral_add ((x.continuous.comp continuous_projIcc).intervalIntegrable ..)
          ((y.continuous.comp continuous_projIcc).intervalIntegrable ..)
      map_smul' := fun c x => by
        ext t
        exact intervalIntegral.integral_smul c _ }
    1 (fun x => by simpa using primitive_norm x)

abbrev PathState (n : ℕ) := Fin n → ComplexPath

def pathValue {n : ℕ} (y : PathState n) (t : PulseTime) : Fin n → ℂ := fun i => y i t

def fieldValue {n : ℕ} (Q : Fin n → MvPolynomial (Fin n) ℝ) (x : Fin n → ℂ) : Fin n → ℂ :=
  fun i => MvPolynomial.aeval x (Q i)

def pathField {n : ℕ} (Q : Fin n → MvPolynomial (Fin n) ℝ) (y : PathState n) : PathState n :=
  fun i => MvPolynomial.aeval y (Q i)

theorem pathField_apply {n : ℕ} (Q : Fin n → MvPolynomial (Fin n) ℝ) (y : PathState n)
    (i : Fin n) (t : PulseTime) : pathField Q y i t = fieldValue Q (pathValue y t) i := by
  change (MvPolynomial.eval₂ (algebraMap ℝ ComplexPath) y (Q i)) t = MvPolynomial.eval₂ (algebraMap ℝ ℂ) _ (Q i)
  rw [MvPolynomial.eval₂_eq',MvPolynomial.eval₂_eq']
  simp [pathValue,ContinuousMap.sum_apply,ContinuousMap.prod_apply]

theorem pathField_analytic {n : ℕ} (Q : Fin n → MvPolynomial (Fin n) ℝ) (u : PathState n) :
    AnalyticAt ℂ (pathField Q) u := by
  apply analyticAt_pi_iff.mpr
  intro i
  change AnalyticAt ℂ (fun y : PathState n => MvPolynomial.eval₂ (algebraMap ℝ ComplexPath) y (Q i)) u
  simp_rw [MvPolynomial.eval₂_eq']
  apply Finset.analyticAt_fun_sum
  intro e _
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_prod
  intro j _
  exact ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin n => ComplexPath) j).analyticAt u).pow _

theorem norm_pathValue {n : ℕ} (y : PathState n) (t : PulseTime) : ‖pathValue y t‖ ≤ ‖y‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  exact ((y i).norm_coe_le_norm t).trans (norm_le_pi_norm y i)

theorem norm_pathField {n : ℕ} (Q : Fin n → MvPolynomial (Fin n) ℝ) {R M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x, ‖x‖ ≤ R → ‖fieldValue Q x‖ ≤ M) {y : PathState n} (hy : ‖y‖ ≤ R) :
    ‖pathField Q y‖ ≤ M := by
  apply (pi_norm_le_iff_of_nonneg hM).2
  intro i
  apply (ContinuousMap.norm_le _ hM).2
  intro t
  rw [pathField_apply]
  exact (norm_le_pi_norm _ i).trans (hb _ ((norm_pathValue y t).trans hy))

theorem pathField_lipschitz {n : ℕ} (Q : Fin n → MvPolynomial (Fin n) ℝ) {R : ℝ} {K : ℝ≥0}
    (h : LipschitzOnWith K (fieldValue Q) (closedBall 0 R)) :
    LipschitzOnWith K (pathField Q) (closedBall 0 R) := by
  apply LipschitzOnWith.of_dist_le_mul; intro y hy z hz
  rw [dist_eq_norm,dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg K.coe_nonneg (norm_nonneg _))).2; intro i
  apply (ContinuousMap.norm_le _ (by positivity)).2; intro t
  change ‖pathField Q y i t - pathField Q z i t‖ ≤ _
  rw [pathField_apply,pathField_apply]
  have mem {a : PathState n} (ha : a ∈ closedBall 0 R) : pathValue a t ∈ closedBall 0 R := by
    simp only [mem_closedBall,dist_zero_right] at ha ⊢
    exact (norm_pathValue a t).trans ha
  have H := h.dist_le_mul _ (mem hy) _ (mem hz)
  rw [dist_eq_norm,dist_eq_norm] at H
  exact (norm_le_pi_norm (fieldValue Q (pathValue y t)-fieldValue Q (pathValue z t)) i).trans
    (H.trans (mul_le_mul_of_nonneg_left (norm_pathValue (y-z) t) K.coe_nonneg))

def constantPath (n : ℕ) : (Fin n → ℂ) →L[ℂ] PathState n :=
  ContinuousLinearMap.pi fun i => (ContinuousLinearMap.const ℂ PulseTime).comp (ContinuousLinearMap.proj i)

def integratePath (n : ℕ) : PathState n →L[ℂ] PathState n :=
  ContinuousLinearMap.pi fun i => volterra.comp (ContinuousLinearMap.proj i)

theorem constantPath_norm {n : ℕ} (x : Fin n → ℂ) : ‖constantPath n x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ => norm_le_pi_norm x i

theorem integratePath_norm {n : ℕ} (x : PathState n) : ‖integratePath n x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  exact (primitive_norm (x i)).trans (norm_le_pi_norm x i)

/-- A polynomial pulse has a jointly analytic trajectory in complex duration and initial
state throughout a quantitative product of balls. The output is an actual solution of
the rescaled integral equation and its displacement is bounded by duration times M. -/
theorem analytic_polynomial_pulse {n : ℕ} (Q : Fin n → MvPolynomial (Fin n) ℝ)
    {R δ M : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hM : 0 ≤ M) {K : ℝ≥0}
    (hsize : δ*M ≤ R/2) (hsmall : δ*K ≤ 1/2)
    (hb : ∀ x, ‖x‖ ≤ R → ‖fieldValue Q x‖ ≤ M)
    (hlip : LipschitzOnWith K (fieldValue Q) (closedBall 0 R)) :
    ∃ Y : (ℂ × (Fin n → ℂ)) → PathState n,
      AnalyticOnNhd ℂ Y (ball 0 δ ×ˢ ball 0 (R/2)) ∧
      ∀ z x, ‖z‖ < δ → ‖x‖ < R/2 →
        ‖Y (z,x)‖ < R ∧ ‖Y (z,x) - constantPath n x‖ ≤ ‖z‖*M ∧
        ∀ i (t : PulseTime), Y (z,x) i t = x i + z * ∫ s in (0:ℝ)..t.val,
          fieldValue Q (pathValue (Y (z,x)) (timeClip s)) i := by
  let W : Set (ℂ × (Fin n → ℂ)) := ball 0 δ ×ˢ ball 0 (R/2)
  let A := fun (a : (ℂ × (Fin n → ℂ)) × PathState n) =>
    constantPath n a.1.2 + a.1.1 • integratePath n (pathField Q a.2)
  have hm (p : ℂ × (Fin n → ℂ)) (hp : p ∈ W) (y : PathState n) (hy : y ∈ closedBall 0 R) :
      A (p,y) ∈ ball 0 R := by
    rw [mem_ball_zero_iff]
    have hc := constantPath_norm p.2
    have hx := mem_ball_zero_iff.mp hp.2
    have hz := mem_ball_zero_iff.mp hp.1
    have hh := norm_pathField Q hM hb (mem_closedBall_zero_iff.mp hy)
    apply (norm_add_le _ _).trans_lt
    rw [norm_smul]
    have hmul := mul_le_mul hz.le ((integratePath_norm _).trans hh) (norm_nonneg _) hδ.le
    linarith
  have hcontract (p : ℂ × (Fin n → ℂ)) (hp : p ∈ W) :
      LipschitzOnWith (1/2 : ℝ≥0) (fun y => A (p,y)) (closedBall 0 R) := by
    apply LipschitzOnWith.of_dist_le_mul; intro y hy z hz
    change dist (constantPath n p.2 + p.1 • integratePath n (pathField Q y))
      (constantPath n p.2 + p.1 • integratePath n (pathField Q z)) ≤ _
    rw [dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub p.1 (integratePath n (pathField Q y)) (integratePath n (pathField Q z)),
      norm_smul,← (integratePath n).map_sub]
    have H := (pathField_lipschitz Q hlip).dist_le_mul _ hy _ hz
    rw [dist_eq_norm] at H
    calc
      _ ≤ ‖p.1‖ * ((K:ℝ)*dist y z) := mul_le_mul_of_nonneg_left ((integratePath_norm _).trans H) (norm_nonneg _)
      _ ≤ (1/2:ℝ)*dist y z := by rw [← mul_assoc]; gcongr; exact
        (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hp.1).le K.coe_nonneg).trans hsmall
      _ = _ := by norm_num
  have hA (p : ℂ × (Fin n → ℂ)) (y : PathState n) : AnalyticAt ℂ A (p,y) := by
    apply AnalyticAt.add
    · exact ((constantPath n).analyticAt _).comp (analyticAt_snd.comp analyticAt_fst)
    · exact (analyticAt_fst.comp analyticAt_fst).smul (((integratePath n).analyticAt _).comp
        ((pathField_analytic Q _).comp analyticAt_snd))
  obtain ⟨Y,hY,hfix⟩ := analytic_picard (isOpen_ball.prod isOpen_ball) A hR
    (show (1/2:ℝ≥0)<1 by norm_num) hm hcontract (fun p _ y _ => hA p y)
  refine ⟨Y,hY,fun z x hz hx => ?_⟩
  have hp : (z,x) ∈ W := ⟨mem_ball_zero_iff.mpr hz,mem_ball_zero_iff.mpr hx⟩
  obtain ⟨hy,he⟩ := hfix (z,x) hp
  have hnorm := mem_ball_zero_iff.mp hy
  change constantPath n x + z • integratePath n (pathField Q (Y (z,x))) = _ at he
  refine ⟨hnorm,?_,fun i t => ?_⟩
  · have e : Y (z,x) - constantPath n x = z • integratePath n (pathField Q (Y (z,x))) := (congrArg (· - constantPath n x) he.symm).trans (by abel)
    rw [e,norm_smul]
    exact mul_le_mul_of_nonneg_left ((integratePath_norm _).trans (norm_pathField Q hM hb hnorm.le)) (norm_nonneg _)
  · have h := congrArg (fun y : PathState n => y i t) he.symm
    change _ = x i + z * ∫ s in (0:ℝ)..t.val, pathField Q (Y (z,x)) i (timeClip s) at h
    simpa only [pathField_apply] using h

end PredictiveMemory.LowerPulse
