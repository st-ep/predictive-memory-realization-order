import PredictiveMemory.BUpperTube
import PredictiveMemory.Contraction

/-! Measurable-input energy estimate for a complex perturbation of the
chord. The estimate applies to a path wherever it solves the complex
equation in the tube. Existence and holomorphy of such a path are separate
requirements. -/

noncomputable section
open Set Filter MeasureTheory Real Complex Metric
open scoped Topology NNReal
namespace PredictiveMemory.Cubic

def squaredDeviation {n : ℕ} (w : Upper.CState n) : ℝ := ∑ i, ((w i).re^2+(w i).im^2)

theorem squaredDeviation_nonneg {n : ℕ} (w : Upper.CState n) : 0 ≤ squaredDeviation w :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem squaredDeviation_deriv {n : ℕ} {w : ℝ → Upper.CState n} {d : Upper.CState n} {t : ℝ}
    (h : HasDerivAt w d t) :
    HasDerivAt (fun s => squaredDeviation (w s)) (2*realPair (w t) d) t := by
  rw [realPair_apply,Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  have hi := hasDerivAt_pi.mp h i
  have h₁ := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hi
  have h₂ := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hi
  convert (h₁.pow 2).add (h₂.pow 2) using 1
  simp
  ring

/-- At every velocity of a scalar-input solution, the complex perturbation
contributes a bounded forcing to the derivative of the squared distance. -/
theorem chord_velocity_bound (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (U : NormalizedUnit n 1) (v : Control 1) (x : Control n)
      (w : Upper.CState n) (d : ℂ), ‖w‖ < r →
      let z := Upper.complexify x.val + w
      let A := fun i => Upper.complexComponent U (0 : Fin 1).succ i z
      2*realPair w (complexField U v z + d • A - Upper.complexify (U.field x.val v)) ≤
        -squaredDeviation w/3 + 3*(40*(n:ℝ)*‖d‖)^2 := by
  obtain ⟨R,hR,h⟩ := complex_spatial_dissipation n 1
  refine ⟨min R (1/8),lt_min hR (by norm_num),fun U v x w d hw => ?_⟩
  let z := Upper.complexify x.val+w
  let A := fun i => Upper.complexComponent U (0:Fin 1).succ i z
  let c := 40*(n:ℝ)*‖d‖
  let E := squaredDeviation w
  have he : 0 ≤ E := squaredDeviation_nonneg _
  have hz : z ∈ tube n := by
    apply Upper.ball_subset_tube x.2
    change dist (Upper.complexify x.val+w) (Upper.complexify x.val)<1/4
    simpa [dist_eq_norm] using (hw.trans_le (min_le_right _ _)).trans (by norm_num : (1:ℝ)/8<1/4)
  have hscale (i) : ‖(d • A) i‖ ≤ 20*‖d‖ := by
    rw [Pi.smul_apply,norm_smul]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left ((Upper.complexComponent_spec U _ i).2.1 z hz) (norm_nonneg d)
  have hcoord (i : Fin n) : ‖w i‖ ≤ sqrt E := by
    apply (Real.le_sqrt (norm_nonneg _) he).mpr
    rw [Complex.sq_norm,Complex.normSq_apply,←sq,←sq]
    exact Finset.single_le_sum (f:=fun j => (w j).re^2+(w j).im^2)
      (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)
  have herr : realPair w (d • A) ≤ c*sqrt E := by
    rw [realPair_apply]
    have hsum (i : Fin n) : (w i).re*((d • A) i).re + (w i).im*((d • A) i).im ≤ 2*(sqrt E*(20*‖d‖)) := by
      have component {a b : ℝ} (ha : |a| ≤ ‖w i‖) (hb : |b| ≤ ‖(d • A) i‖) :
          a*b ≤ sqrt E*(20*‖d‖) := (le_abs_self _).trans (abs_mul a b ▸
            mul_le_mul (ha.trans (hcoord i)) (hb.trans (hscale i)) (abs_nonneg _) (sqrt_nonneg _))
      linarith only [component (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _),
        component (Complex.abs_im_le_norm _) (Complex.abs_im_le_norm _)]
    exact (Finset.sum_le_sum (fun i _ => hsum i)).trans_eq (by simp [c]; ring)
  have hspace := h U v x w (hw.trans_le (min_le_left _ _))
  change realPair w (complexField U v z - Upper.complexify (U.field x.val v)) ≤ -E/3 at hspace
  change 2*realPair w (complexField U v z + d • A - _) ≤ -E/3 + 3*c^2
  rw [add_sub_right_comm,map_add]
  nlinarith only [Real.sq_sqrt he, hspace,herr,sq_nonneg (sqrt E-3*c)]

/-- Integrating factor for an a.e. energy inequality on a finite window.
It is uniform in the window length and requires absolute continuity. -/
theorem energy_barrier {e : ℝ → ℝ} {T M : ℝ} (hT : 0 ≤ T)
    (hAC : AbsolutelyContinuousOnInterval e 0 T) (h0 : e 0 ≤ M)
    (hder : ∀ᵐ t : ℝ, t ∈ Ioc 0 T → deriv e t ≤ (M-e t)/3) : e T ≤ M := by
  let f (t : ℝ) := Real.exp (t/3)
  let g (t : ℝ) := f t*(e t-M)
  have hd t : HasDerivAt f (f t/3) t := by
    simpa [f,div_eq_mul_inv,mul_assoc] using ((hasDerivAt_id t).div_const 3).exp
  have hACf : AbsolutelyContinuousOnInterval f 0 T := by
    have hc : ContDiff ℝ 1 f := by dsimp [f]; fun_prop
    obtain ⟨K,hK⟩ := hc.contDiffOn.exists_lipschitzOnWith (by norm_num)
      (convex_Icc (min 0 T) (max 0 T)) isCompact_Icc
    exact hK.absolutelyContinuousOnInterval
  have hACg : AbsolutelyContinuousOnInterval g 0 T :=
    hACf.fun_mul (hAC.sub (LipschitzWith.const (α:=ℝ) M).lipschitzOnWith.absolutelyContinuousOnInterval)
  have hnon : ∀ᵐ t ∂volume.restrict (Ioc 0 T), deriv g t ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hder,hAC.ae_differentiableAt] with t ht he hmem
    have he' := he (show t ∈ uIcc (0:ℝ) T from by rw [uIcc_of_le hT]; exact Ioc_subset_Icc_self hmem)
    have hg := (hd t).mul (he'.hasDerivAt.sub_const M)
    have h : deriv g t = f t/3*(e t-M)+f t*deriv e t := hg.deriv
    rw [h]
    nlinarith only [mul_le_mul_of_nonneg_left (ht hmem) (exp_pos (t/3)).le]
  have hI : ∫ t in (0:ℝ)..T, deriv g t ≤ 0 := by
    rw [intervalIntegral.integral_of_le hT]
    exact integral_nonpos_of_ae hnon
  rw [hACg.integral_deriv_eq_sub] at hI
  have hstart : g 0 ≤ 0 := by simpa [g,f] using sub_nonpos.mpr h0
  have hend : f T*(e T-M) ≤ 0 := by change g T ≤ 0; linarith
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hend (exp_pos _))

end PredictiveMemory.Cubic
