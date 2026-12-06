import PredictiveMemory.LowerFamilyJets
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic

/-! Radial Schwarz decay for the actual polynomial selector remainders, and
Cauchy estimates on a shrinking ball for the lifted Lie derivations. -/

noncomputable section
open Set Metric Finset
namespace PredictiveMemory.LowerPulse
open LowerFamily

/-- Vanishing of every monomial below order d in a real polynomial gives the
full d-th power loss when restricting its complex extension to a smaller polydisc. -/
theorem selector_radial_bound {n d : ℕ} {p : Poly n} (hv : Vanishes (d : ℤ) p)
    {h R M : ℝ} (hh : 0 < h) (hR : h ≤ R)
    (hb : ∀ z : Fin (n+1) → ℂ, ‖z‖ ≤ R → ‖MvPolynomial.aeval z p‖ ≤ M)
    (z : Fin (n+1) → ℂ) (hz : ‖z‖ ≤ h) :
    ‖MvPolynomial.aeval z p‖ ≤ M*(h/R)^d := by
  let a := fun e : Fin (n+1) →₀ ℕ => ((MvPolynomial.coeff e p:ℝ):ℂ) * ∏ j, z j ^ e j
  let Q := fun w : ℂ => ∑ e ∈ p.support, a e * w^(degree e-d)
  have hfac (w : ℂ) : MvPolynomial.aeval (w • z) p = w^d * Q w := by
    change p.eval₂ (algebraMap ℝ ℂ) (w • z) = _
    rw [MvPolynomial.eval₂_eq']
    simp only [Q,mul_sum]
    apply sum_congr rfl; intro e he
    have hde : d ≤ degree e := by exact_mod_cast hv e he
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    dsimp [a,degree] at *
    rw [show w ^ (∑ j, e j) = w^d*w^((∑ j,e j)-d) by rw [←pow_add,Nat.add_sub_of_le hde]]
    ring
  let T := R/h
  have hT : 0 < T := div_pos (hh.trans_le hR) hh
  have hQ : Differentiable ℂ Q := by dsimp [Q]; fun_prop
  have hw (w : ℂ) (hw : w ∈ frontier (ball (0:ℂ) T)) : ‖Q w‖ ≤ M/T^d := by
    have hw' : ‖w‖ = T := by simpa [mem_sphere] using frontier_ball_subset_sphere hw
    have hz' : ‖w • z‖ ≤ R := by
      rw [norm_smul,hw']
      exact (mul_le_mul_of_nonneg_left hz hT.le).trans_eq (div_mul_cancel₀ R hh.ne')
    have hm := hb _ hz'
    rw [hfac,norm_mul,norm_pow,hw'] at hm
    exact (le_div_iff₀ (pow_pos hT _)).mpr (by rwa [mul_comm])
  have h1 : (1:ℂ) ∈ closure (ball (0:ℂ) T) := by
    rw [closure_ball _ hT.ne',mem_closedBall,dist_zero_right,norm_one]
    exact (one_le_div hh).mpr hR
  have hq := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hQ.diffContOnCl hw h1
  have h := hfac 1
  simp at h
  rw [h]
  convert hq using 1
  simp [T,div_eq_mul_inv,mul_pow]

/-- On the half ball a sup-norm bound supplies the derivative bound 4M/r,
uniformly in dimension. -/
theorem cauchy_half {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {f : E → V} {r M : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball 0 r))
    (hb : ∀ z ∈ ball (0:E) r, ‖f z‖ ≤ M) {x : E} (hx : x ∈ ball (0:E) (r/2)) :
    ‖fderiv ℂ f x‖ ≤ 4*M/r := by
  have hhalf : 0 < r/2 := half_pos hr
  have hsub : ball x (r/2) ⊆ ball (0:E) r := by
    intro z hz
    have hzx := mem_ball.mp hz
    have hx' := mem_ball.mp hx
    exact mem_ball.mpr (by linarith [dist_triangle z x 0])
  have hmap : MapsTo f (ball x (r/2)) (closedBall (f x) (2*M)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hb z (hsub hz),hb x (hsub (mem_ball_self hhalf))])
  have h := Complex.norm_fderiv_le_div_of_mapsTo_ball (hf.mono hsub) hmap hhalf
  convert h using 1; ring


/-- Cauchy on the half ball bounds one writing bracket independently of radius:
the small size Cr of the selector exactly pays for differentiation of V. -/
theorem bracket_half {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U V : E → E} {r C B : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hU : DifferentiableOn ℂ U (ball 0 r)) (hV : DifferentiableOn ℂ V (ball 0 r))
    (hUb : ∀ z ∈ ball (0:E) r, ‖U z‖ ≤ C*r) (hVb : ∀ z ∈ ball (0:E) r, ‖V z‖ ≤ B)
    {x : E} (hx : x ∈ ball (0:E) (r/2)) :
    ‖fderiv ℂ V x (U x) - fderiv ℂ U x (V x)‖ ≤ 8*C*B := by
  have hxr := ball_subset_ball (show r/2 ≤ r by linarith) hx
  have h₁ := (fderiv ℂ V x).le_opNorm (U x)
  have h₂ := (fderiv ℂ U x).le_opNorm (V x)
  have h₃ := mul_le_mul (cauchy_half hr hV hVb hx) (hUb x hxr) (norm_nonneg _) (by positivity)
  have h₄ := mul_le_mul (cauchy_half hr hU hUb hx) (hVb x hxr) (norm_nonneg _) (by positivity)
  refine (norm_sub_le _ _).trans ((add_le_add (h₁.trans h₃) (h₂.trans h₄)).trans_eq ?_)
  field_simp; ring

/-- The reading lift has the same radius-independent bound; e is the first-coordinate
direction and l evaluates the first component, both of operator norm at most one. -/
theorem read_half {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (l : E →L[ℂ] ℂ) (e : E) (hl : ‖l‖ ≤ 1) (he : ‖e‖ ≤ 1)
    {U : E → E} {p : E → ℂ} {r C B : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hU : DifferentiableOn ℂ U (ball 0 r)) (hp : DifferentiableOn ℂ p (ball 0 r))
    (hUb : ∀ z ∈ ball (0:E) r, ‖U z‖ ≤ C*r) (hpb : ∀ z ∈ ball (0:E) r, ‖p z‖ ≤ B)
    {x : E} (hx : x ∈ ball (0:E) (r/2)) :
    ‖fderiv ℂ p x (U x) + l (fderiv ℂ U x e) * p x‖ ≤ 8*C*B := by
  have hxr := ball_subset_ball (show r/2 ≤ r by linarith) hx
  have h₁ := (fderiv ℂ p x).le_opNorm (U x)
  have h₃ := mul_le_mul (cauchy_half hr hp hpb hx) (hUb x hxr) (norm_nonneg _) (by positivity)
  have he' : ‖fderiv ℂ U x e‖ ≤ 4*(C*r)/r :=
    ((fderiv ℂ U x).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) he).trans (cauchy_half hr hU hUb hx))
  have hl' := (l.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hl).trans he')
  have h₄ := mul_le_mul hl' (hpb x hxr) (norm_nonneg _) (by positivity)
  rw [← norm_mul] at h₄
  refine (norm_add_le _ _).trans ((add_le_add (h₁.trans h₃) h₄).trans_eq ?_)
  field_simp; ring


/-- Analyticity and bounded local coordinates on a complex amplitude ball give the
amplitude Hessian needed for the nonlinear inverse. The bound is independent of the
dimension of the amplitude space; there is no factor counting reserved intervals. -/
theorem amplitude_hessian {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {F : E → V} {r M : ℝ} (hr : 0 < r) (hf : AnalyticOnNhd ℂ F (ball 0 r))
    (hb : ∀ z ∈ ball (0:E) r, ‖F z‖ ≤ M) {x : E} (hx : x ∈ ball (0:E) (r/2/2)) :
    ‖fderiv ℂ (fderiv ℂ F) x‖ ≤ 32*M/r^2 := by
  have hd : DifferentiableOn ℂ F (ball 0 r) := fun z hz => (hf z hz).differentiableAt.differentiableWithinAt
  have hd' : DifferentiableOn ℂ (fderiv ℂ F) (ball 0 (r/2)) := fun z hz =>
    ((hf z (ball_subset_ball (show r/2 ≤ r by linarith) hz)).fderiv.differentiableAt).differentiableWithinAt
  have H := cauchy_half (half_pos hr) hd' (fun z hz => cauchy_half hr hd hb hz) hx
  convert H using 1
  field_simp; ring

end PredictiveMemory.LowerPulse
