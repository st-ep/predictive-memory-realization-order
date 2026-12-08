import PredictiveMemory.BUpperDissipation
import PredictiveMemory.UpperJets

/-! The Hermitian quadratic form of the complex spatial derivative at a real
interior point. The proof identifies the real and complex derivatives of
the *same* frozen input field. -/

noncomputable section
open Set Metric Filter Complex
open scoped Topology
namespace PredictiveMemory.Cubic

def complexField {n m : ℕ} (U : NormalizedUnit n m) (v : Control m) (z : Upper.CState n) : Upper.CState n :=
  fun i => Upper.complexComponent U 0 i z + ∑ j, (v.val j : ℂ)*Upper.complexComponent U j.succ i z

theorem complexField_agrees {n m : ℕ} (U : NormalizedUnit n m) (v : Control m)
    {x : State n} (hx : x ∈ cube n) :
    complexField U v (Upper.complexify x) = Upper.complexify (U.field x v) := by
  ext i
  change Upper.complexComponent U 0 i _ + ∑ j, _*_ =
    ((U.drift x i + ∑ j,v.val j * U.actuator j x i : ℝ) : ℂ)
  simp [Upper.complexComponent_spec U _ _ |>.2.2 x hx, Upper.realComponent]

theorem complexField_holo {n m : ℕ} (U : NormalizedUnit n m) (v : Control m) :
    DifferentiableOn ℂ (complexField U v) (tube n) := by
  intro z hz
  apply differentiableWithinAt_pi.mpr
  intro i
  apply ((Upper.complexComponent_spec U 0 i).1 z hz).add
  exact DifferentiableWithinAt.fun_sum fun j _ =>
    ((Upper.complexComponent_spec U j.succ i).1 z hz).const_mul _

/-- At a real interior point the real and imaginary directions separately
obey the contraction inequality. This gives the Hermitian-part bound for
every complex direction of the normalized analytic extension. -/
theorem complex_jacobian_at_real {n m : ℕ} (U : NormalizedUnit n m) (v : Control m)
    {x : State n} (hx : x ∈ interior (cube n)) (w : Upper.CState n) :
    let A := fderiv ℂ (complexField U v) (Upper.complexify x)
    2*∑ i, ((w i).re*(A w i).re + (w i).im*(A w i).im) ≤
      -∑ i, ((w i).re^2 + (w i).im^2) := by
  let F (y : State n) := U.field y v
  let D := fderiv ℝ F x
  let G := complexField U v
  let lift : State n →L[ℝ] Upper.CState n :=
    ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
  let A := fderiv ℂ G (lift x)
  have hG : DifferentiableAt ℂ G (lift x) := (complexField_holo U v).differentiableAt
    (mem_of_superset (ball_mem_nhds _ (by norm_num : 0 < (1:ℝ)/4)) (fun _ hz =>
      Upper.ball_subset_tube (interior_subset hx) hz))
  have hF : DifferentiableAt ℝ F x := (real_jacobian_dissipation U v hx 0).1
  have hp : HasFDerivAt (fun y => G (lift y)) ((A.restrictScalars ℝ).comp lift) x :=
    (hG.hasFDerivAt.restrictScalars ℝ).comp x lift.hasFDerivAt
  have hp' : HasFDerivAt (fun y => G (lift y)) (lift.comp D) x := by
    apply (lift.hasFDerivAt.comp x hF.hasFDerivAt).congr_of_eventuallyEq
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    exact complexField_agrees U v hy
  have hder (d : State n) : A (lift d) = lift (D d) :=
    DFunLike.congr_fun (hp.unique hp') d
  let a : State n := fun i => (w i).re
  let b : State n := fun i => (w i).im
  have hw : w = lift a + I • lift b := by
    ext i
    change w i = ((w i).re:ℂ) + I*((w i).im:ℂ)
    rw [mul_comm,Complex.re_add_im]
  have hA : A w = lift (D a) + I • lift (D b) := by rw [hw,map_add,map_smul,hder,hder]
  change 2*∑ i, ((w i).re*(A w i).re + (w i).im*(A w i).im) ≤ _
  rw [hA]
  have hcomp (i) : (lift (D a) + I • lift (D b)) i =
      ((D a i : ℝ):ℂ) + I*((D b i : ℝ):ℂ) := rfl
  simp only [hcomp,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.I_re,zero_mul,
    Complex.I_im,Complex.ofReal_im,one_mul,sub_zero,add_zero,Complex.add_im,Complex.mul_im,
    zero_add,Finset.sum_add_distrib]
  have ha := (real_jacobian_dissipation U v hx a).2
  have hb := (real_jacobian_dissipation U v hx b).2
  change 2*((∑ i,a i*D a i)+(∑ i,b i*D b i)) ≤ -((∑ i,(a i)^2)+(∑ i,(b i)^2))
  linarith

/-- Two fixed radius losses give a uniform Jacobian modulus. All constants
are independent of the population, the frozen signal and the particular
holomorphic component. No bound on a derivative outside the tube is used. -/
theorem jacobian_modulus {n : ℕ} {f : Upper.CState n → ℂ} {B : ℝ}
    (hf : DifferentiableOn ℂ f (tube n)) (hB : ∀ z ∈ tube n, ‖f z‖ ≤ B)
    {x : State n} (hx : x ∈ cube n) {z : Upper.CState n}
    (hz : dist z (Upper.complexify x) < 1/8) :
    dist (fderiv ℂ f z) (fderiv ℂ f (Upper.complexify x)) ≤
      256*B*dist z (Upper.complexify x) := by
  let c := Upper.complexify x
  have hsmall : ball c (1/8:ℝ) ⊆ tube n :=
    fun _ hw => Upper.ball_subset_tube hx ((mem_ball.mp hw).trans (by norm_num))
  have hD (w : Upper.CState n) (hw : w ∈ ball c (1/8:ℝ)) : ‖fderiv ℂ f w‖ ≤ 16*B := by
    have hsub : ball w (1/8:ℝ) ⊆ tube n := by
      intro y hy
      apply Upper.ball_subset_tube hx
      change dist y c < _
      exact (dist_triangle y w c).trans_lt (by linarith [mem_ball.mp hw,mem_ball.mp hy])
    have hmaps : MapsTo f (ball w (1/8:ℝ)) (closedBall (f w) (2*B)) := by
      intro y hy
      change dist (f y) (f w) ≤ _
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hB y (hsub hy),hB w (hsmall hw)])
    convert Complex.norm_fderiv_le_div_of_mapsTo_ball (hf.mono hsub) hmaps (by norm_num) using 1; ring
  have hmaps : MapsTo (fderiv ℂ f) (ball c (1/8:ℝ)) (closedBall (fderiv ℂ f c) (32*B)) := by
    intro w hw
    change dist _ _ ≤ _
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hD w hw,hD c (mem_ball_self (by norm_num))])
  have hd := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (Upper.jacobian_holo isOpen_ball (hf.mono hsmall)) hmaps hz
  convert hd using 1; ring

theorem complexField_component_bound {n m : ℕ} (U : NormalizedUnit n m) (v : Control m)
    {z : Upper.CState n} (hz : z ∈ tube n) (i : Fin n) :
    ‖complexField U v z i‖ ≤ 20*(m+1:ℝ) := by
  apply (norm_add_le ..).trans
  have hs := (norm_sum_le (Finset.univ : Finset (Fin m)) (fun j => (v.val j:ℂ)*Upper.complexComponent U j.succ i z)).trans
    (Finset.sum_le_sum (g:=fun _ => (20:ℝ)) (fun j _ => by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (v.property j)).trans ((Upper.complexComponent_spec U j.succ i).2.1 z hz)))
  simpa [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (add_le_add ((Upper.complexComponent_spec U 0 i).2.1 z hz) hs).trans_eq (by simp; ring)

theorem complexField_component_jacobian_modulus {n m : ℕ} (U : NormalizedUnit n m) (v : Control m)
    {x : State n} (hx : x ∈ cube n) {z : Upper.CState n} (hz : dist z (Upper.complexify x) < 1/8) (i : Fin n) :
    dist (fderiv ℂ (fun y => complexField U v y i) z)
      (fderiv ℂ (fun y => complexField U v y i) (Upper.complexify x)) ≤
      256*(20*(m+1:ℝ))*dist z (Upper.complexify x) :=
  jacobian_modulus (fun y hy => differentiableWithinAt_pi.mp (complexField_holo U v y hy) i)
    (fun _ hy => complexField_component_bound U v hy i) hx hz

end PredictiveMemory.Cubic
