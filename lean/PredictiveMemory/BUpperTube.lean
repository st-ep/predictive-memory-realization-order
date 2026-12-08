import PredictiveMemory.BUpperComplexField
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Uniform Hermitian-part bound on a complex tube of the real state cube. -/

noncomputable section
open Set Metric Real Complex Filter
open scoped Topology
namespace PredictiveMemory.Cubic

private def energy {n : ℕ} (w : Upper.CState n) := ∑ i, ((w i).re^2+(w i).im^2)

private theorem norm_sq_le_energy {n : ℕ} (w : Upper.CState n) : ‖w‖^2 ≤ energy w := by
  have he : 0 ≤ energy w := Finset.sum_nonneg fun _ _ => by positivity
  have h : ‖w‖ ≤ Real.sqrt (energy w) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply (Real.le_sqrt (norm_nonneg _) he).mpr
    rw [Complex.sq_norm,Complex.normSq_apply,←sq,←sq]
    exact Finset.single_le_sum (f:=fun k => (w k).re^2+(w k).im^2) (fun k _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (Real.sq_sqrt he)

private theorem near_interior {n : ℕ} {z : Upper.CState n} {r : ℝ}
    (h : z ∈ Upper.complexTube n r) : ∃ x ∈ interior (cube n), dist z (Upper.complexify x) < r := by
  obtain ⟨x,hx⟩ := mem_iUnion.mp h
  have hc : cube n = closedBall 0 1 := by
    ext a
    simp only [cube,mem_setOf_eq,mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one,Real.norm_eq_abs]
  have hx' : x.val ∈ closure (ball 0 1 : Set (State n)) := by
    rw [closure_ball 0 (by norm_num),←hc]
    exact x.property
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx' (r-dist z (Upper.complexify x.val))
    (sub_pos.mpr (mem_ball.mp hx))
  refine ⟨y,hc ▸ ball_subset_interior_closedBall hy,?_⟩
  apply (dist_triangle _ (Upper.complexify x.val) _).trans_lt
  rw [Upper.complexify_dist]
  linarith

/-- The radius is independent of the unit, input, horizon and population
size. The right side is minus one third of the squared Euclidean norm. -/
theorem complex_tube_dissipation (n m : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (U : NormalizedUnit n m) (v : Control m) (z : Upper.CState n),
      z ∈ Upper.complexTube n r → ∀ w : Upper.CState n,
      let A := fderiv ℂ (complexField U v) z
      ∑ i, ((w i).re*(A w i).re + (w i).im*(A w i).im) ≤
        -(∑ i, ((w i).re^2+(w i).im^2))/3 := by
  let K := 256*(20*(m+1:ℝ))
  have hK : 0<K := by dsimp [K]; positivity
  let r := min (1/8:ℝ) (1/(12*(n+1:ℝ)*K))
  have hr : 0<r := lt_min (by norm_num) (by positivity)
  refine ⟨r,hr,fun U v z hz w => ?_⟩
  obtain ⟨x,hx,hzx⟩ := near_interior hz
  let c := Upper.complexify x
  let G := complexField U v
  let A := fderiv ℂ G z
  let A₀ := fderiv ℂ G c
  have hd : dist z c < 1/8 := hzx.trans_le (min_le_left _ _)
  have hsmall : K * dist z c ≤ 1/(12*(n+1:ℝ)) := by
    have h := (lt_div_iff₀ (by positivity : 0 < 12*(n+1:ℝ)*K)).mp (hzx.trans_le (min_le_right _ _))
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [h]
  have ht : ball c (1/4:ℝ) ⊆ tube n := fun _ hw => Upper.ball_subset_tube (interior_subset hx) hw
  have diff {y} (hy : y ∈ ball c (1/4:ℝ)) : DifferentiableAt ℂ G y :=
    (complexField_holo U v).differentiableAt (mem_of_superset (isOpen_ball.mem_nhds hy) ht)
  have same {y} (hy : y ∈ ball c (1/4:ℝ)) (i : Fin n) :
      (fderiv ℂ G y w) i = fderiv ℂ (fun z => G z i) y w := by
    have H := (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin n => ℂ) i).hasFDerivAt.comp y (diff hy).hasFDerivAt
    exact DFunLike.congr_fun H.fderiv.symm w
  let σ := 1/(12*(n+1:ℝ))
  have row (i) : ‖A w i-A₀ w i‖ ≤ σ*‖w‖ := by
    let D := fun y => fderiv ℂ (fun z => G z i) y
    have hm := complexField_component_jacobian_modulus U v (interior_subset hx) hd i
    have hm' : ‖D z-D c‖ ≤ σ := (show dist (D z) (D c) ≤ K*dist z c from hm).trans hsmall
    change ‖(fderiv ℂ G z w) i - (fderiv ℂ G c w) i‖ ≤ _
    rw [same (show z ∈ ball c (1/4:ℝ) from hd.trans (by norm_num)) i,same (mem_ball_self (by norm_num)) i]
    exact ((D z-D c).le_opNorm w).trans (mul_le_mul_of_nonneg_right hm' (norm_nonneg _))
  let innerTerm (y : Upper.CState n) (i : Fin n) := (w i).re*(y i).re + (w i).im*(y i).im
  have component (i) : innerTerm (A w) i - innerTerm (A₀ w) i ≤ 2*(σ*‖w‖^2) := by
    let d := A w i-A₀ w i
    have bound {a b : ℝ} (ha : |a| ≤ ‖w i‖) (hb : |b| ≤ ‖d‖) : a*b ≤ σ*‖w‖^2 :=
      calc
        _ ≤ |a| * |b| := abs_mul a b ▸ le_abs_self _
        _ ≤ ‖w‖*(σ*‖w‖) := mul_le_mul (ha.trans (norm_le_pi_norm _ i)) (hb.trans (row i))
          (abs_nonneg _) (norm_nonneg _)
        _ = _ := by ring
    have h₁ := bound (Complex.abs_re_le_norm (w i)) (Complex.abs_re_le_norm d)
    have h₂ := bound (Complex.abs_im_le_norm (w i)) (Complex.abs_im_le_norm d)
    dsimp only [innerTerm,d] at h₁ h₂ ⊢
    simp only [Complex.sub_re,Complex.sub_im] at h₁ h₂
    linarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => component i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hscale : n*(2*σ) ≤ (1:ℝ)/6 := by
    dsimp [σ]
    field_simp
    linarith
  have htotal : n*(2*(σ*‖w‖^2)) ≤ energy w / 6 := by
    calc
      _ = (n*(2*σ))*‖w‖^2 := by ring
      _ ≤ (1/6:ℝ)*(energy w) := mul_le_mul hscale (norm_sq_le_energy w) (sq_nonneg _) (by norm_num)
      _ = _ := by ring
  have hx0 : 2*∑ i, innerTerm (A₀ w) i ≤ -energy w := complex_jacobian_at_real U v hx w
  change (∑ i, innerTerm (A w) i) ≤ -energy w / 3
  linarith only [hsum,htotal,hx0]

/-- Real part of the Euclidean pairing in the given direction, as a real
linear functional of the second argument. -/
def realPair {n : ℕ} (w : Upper.CState n) : Upper.CState n →L[ℝ] ℝ :=
  ∑ i, ((w i).re • Complex.reCLM.comp (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℂ) i) +
    (w i).im • Complex.imCLM.comp (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => ℂ) i))

theorem realPair_apply {n : ℕ} (w z : Upper.CState n) :
    realPair w z = ∑ i, ((w i).re*(z i).re + (w i).im*(z i).im) := by
  simp [realPair,ContinuousLinearMap.sum_apply]

/-- Along a segment joining a real state to its complex perturbation, the
real-input part of the velocity decreases the squared Euclidean deviation.
The radius works for all frozen admissible control values. -/
theorem complex_spatial_dissipation (n m : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (U : NormalizedUnit n m) (v : Control m) (x : Control n)
      (w : Upper.CState n), ‖w‖ < r →
      realPair w (complexField U v (Upper.complexify x.val + w) -
        Upper.complexify (U.field x.val v)) ≤
        -(∑ i, ((w i).re^2+(w i).im^2))/3 := by
  obtain ⟨R,hR,h⟩ := complex_tube_dissipation n m
  refine ⟨min R (1/8),lt_min hR (by norm_num),fun U v x w hw => ?_⟩
  let c := Upper.complexify x.val
  let line (t : ℝ) := c + t • w
  let G := complexField U v
  let f (t : ℝ) := realPair w (G (line t))
  let f' (t : ℝ) := realPair w (fderiv ℂ G (line t) w)
  have distLine (t : ℝ) (ht : t ∈ Icc 0 1) : dist (line t) c ≤ ‖w‖ := by
    simp only [line,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt f (f' t) t := by
    have hD := (complexField_holo U v).differentiableAt
      (mem_of_superset (isOpen_ball.mem_nhds (show line t ∈ ball c (1/4:ℝ) from
        ((distLine t ht).trans_lt (hw.trans_le (min_le_right _ _))).trans (by norm_num))) (Upper.ball_subset_tube x.2))
    have hl : HasDerivAt line w t := by
      simpa [line] using (((hasDerivAt_id t).smul_const w).const_add c)
    exact (realPair w).hasFDerivAt.comp_hasDerivAt t ((hD.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hl)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f f' (by norm_num : (0:ℝ)<1)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Ioo_subset_Icc_self hs))
  have hmem : line t ∈ Upper.complexTube n R := mem_iUnion.mpr ⟨x,
    (distLine t (Ioo_subset_Icc_self ht)).trans_lt (hw.trans_le (min_le_left _ _))⟩
  have hb : f' t ≤ -energy w/3 := by
    simpa only [f',realPair_apply,energy] using h U v (line t) hmem w
  rw [he] at hb
  rw [← complexField_agrees U v x.2,map_sub]
  simpa [f,line,G,c,energy] using hb

end PredictiveMemory.Cubic
