import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Sign
import Mathlib.Tactic

/-! The scalar writes in Section 3, including continuity at polynomials with repeated roots. -/

noncomputable section
open MeasureTheory Filter Set Polynomial
open scoped Topology BigOperators

namespace PredictiveMemory.Replay

abbrev WriteSphere (d : ℕ) := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)

/-- On a write interval, normalized local time is `t/H`. -/
def writePoly {d : ℕ} (p : WriteSphere d) : ℝ[X] :=
  ∑ j : Fin d, monomial j.val (p.val j)

theorem eval_writePoly {d : ℕ} (p : WriteSphere d) (x : ℝ) :
    (writePoly p).eval x = ∑ j : Fin d, p.val j * x ^ j.val := by
  simp [writePoly, eval_finset_sum, eval_monomial]

theorem coeff_writePoly {d : ℕ} (p : WriteSphere d) (j : Fin d) :
    (writePoly p).coeff j.val = p.val j := by
  classical
  simp only [writePoly, finset_sum_coeff, coeff_monomial, Fin.val_inj]
  simp

theorem writePoly_ne_zero {d : ℕ} (p : WriteSphere d) : writePoly p ≠ 0 := by
  intro h
  have hz : p.val = 0 := by
    ext j
    simpa [h] using (coeff_writePoly p j).symm
  have hp := Metric.mem_sphere.mp p.property
  simp [hz] at hp

def write {d : ℕ} (H : ℝ) (p : WriteSphere d) (t : ℝ) : ℝ :=
  Real.sign ((writePoly p).eval (t / H))

theorem write_neg {d : ℕ} (H : ℝ) (p : WriteSphere d) (t : ℝ) :
    write H (-p) t = -write H p t := by
  simp [write, eval_writePoly, Finset.sum_neg_distrib, Real.sign_neg]

theorem abs_write_le {d : ℕ} (H : ℝ) (p : WriteSphere d) (t : ℝ) :
    |write H p t| ≤ 1 := by
  unfold write
  rcases Real.sign_apply_eq ((writePoly p).eval (t / H)) with h | h | h <;> rw [h] <;> norm_num

private theorem measurable_realSign : Measurable Real.sign := by
  unfold Real.sign
  exact measurable_const.ite measurableSet_Iio (measurable_const.ite measurableSet_Ioi measurable_const)

theorem measurable_write {d : ℕ} (H : ℝ) (p : WriteSphere d) : Measurable (write H p) :=
  measurable_realSign.comp ((writePoly p).continuous.measurable.comp (measurable_id.div_const H))

/-- Even a multiple root only excludes one observation time in the continuity proof. -/
theorem ae_eval_ne_zero {d : ℕ} {H : ℝ} (hH : 0 < H) (p : WriteSphere d) :
    ∀ᵐ t : ℝ, (writePoly p).eval (t / H) ≠ 0 := by
  have hf := Polynomial.finite_setOf_isRoot (writePoly_ne_zero p)
  have hinj : Function.Injective (fun t : ℝ => t / H) := by
    intro x y h
    exact (div_left_inj' hH.ne').mp h
  exact (hf.preimage hinj.injOn).countable.ae_notMem volume

theorem ae_write_sq {d : ℕ} {H : ℝ} (hH : 0 < H) (p : WriteSphere d) :
    ∀ᵐ t : ℝ, write H p t * write H p t = 1 := by
  filter_upwards [ae_eval_ne_zero hH p] with t ht
  rcases Real.sign_apply_eq_of_ne_zero _ ht with h | h <;> simp [write, h]

private theorem continuousAt_realSign {x : ℝ} (hx : x ≠ 0) : ContinuousAt Real.sign x := by
  rcases hx.lt_or_gt with h | h
  · apply (continuousAt_congr ((gt_mem_nhds h).mono fun _ hy => Real.sign_of_neg hy)).2
    exact continuousAt_const
  · apply (continuousAt_congr ((lt_mem_nhds h).mono fun _ hy => Real.sign_of_pos hy)).2
    exact continuousAt_const

/-- The `L¹` distance of the incoming writes tends to zero at each coefficient vector. -/
theorem write_l1_tendsto {d : ℕ} {H : ℝ} (hH : 0 < H) (p : WriteSphere d) :
    Tendsto (fun q => ∫ t in (0 : ℝ)..H, |write H q t - write H p t|) (𝓝 p) (𝓝 0) := by
  have hc : ContinuousAt (fun q => ∫ t in (0 : ℝ)..H, |write H q t - write H p t|) p := by
    apply intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => (2 : ℝ))
    · exact .of_forall fun q => (continuous_abs.measurable.comp ((measurable_write H q).sub (measurable_write H p))).aestronglyMeasurable
    · exact .of_forall fun q => .of_forall fun t _ => by
        rw [Real.norm_eq_abs, abs_abs]
        calc |write H q t - write H p t| ≤ |write H q t| + |write H p t| := abs_sub _ _
             _ ≤ 2 := by linarith [abs_write_le H q t, abs_write_le H p t]
    · exact intervalIntegrable_const
    · filter_upwards [ae_eval_ne_zero hH p] with t ht _
      have hpoly : Continuous (fun q : WriteSphere d => (writePoly q).eval (t/H)) := by
        simp_rw [eval_writePoly]
        apply continuous_finset_sum
        intro j _
        exact ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val).mul continuous_const
      have hw : ContinuousAt (fun q : WriteSphere d => write H q t) p :=
        (continuousAt_realSign ht).comp (f := fun q : WriteSphere d => (writePoly q).eval (t/H)) hpoly.continuousAt
      exact continuous_abs.continuousAt.comp (hw.sub continuousAt_const)
  simpa using hc.tendsto

end PredictiveMemory.Replay
