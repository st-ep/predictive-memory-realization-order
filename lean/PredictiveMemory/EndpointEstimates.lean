import PredictiveMemory.Model
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic

/-! Continuous dependence for the integral equation. The integrating factor is
applied to the primitive of the distance, which is differentiable even when the
two inputs are merely measurable. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology NNReal
namespace PredictiveMemory.Replay

/-- Integral Grönwall with a nonnegative continuous majorized function. -/
theorem integral_gronwall {D : ℝ → ℝ} {a b K δ : ℝ} (hab : a ≤ b)
    (hD : ContinuousOn D (Icc a b)) (hn : ∀ t ∈ Icc a b, 0 ≤ D t)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (h : ∀ t ∈ Icc a b, D t ≤ δ + K * ∫ s in a..t, D s) :
    ∀ t ∈ Icc a b, D t ≤ δ * Real.exp (K*(t-a)) := by
  let d := fun t : ℝ => D (projIcc a b hab t)
  have hc : Continuous d := (continuousOn_iff_continuous_restrict.mp hD).comp continuous_projIcc
  have he : EqOn d D (Icc a b) := fun t ht => by simp [d, projIcc_of_mem hab ht]
  let v := fun t : ℝ => δ + K*∫ s in a..t, d s
  have hv (t : ℝ) : HasDerivAt v (K*d t) t := by
    exact ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul K).const_add δ
  have hmaj (t : ℝ) (ht : t ∈ Icc a b) : D t ≤ v t := by
    have hI : (∫ s in a..t, d s) = ∫ s in a..t, D s := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht.1]
      exact he.mono (Icc_subset_Icc_right ht.2)
    simpa [v,hI] using h t ht
  have hn' (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ v t := (hn t ht).trans (hmaj t ht)
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le (f := v) (f' := fun t => K*d t)
    (K := K) (ε := 0) (δ := δ) (a := a) (b := b)
    ((continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt).continuousOn)
    (fun t _ => (hv t).hasDerivWithinAt) (by simp [v, Real.norm_eq_abs, abs_of_nonneg hδ])
    (by
      intro t ht
      have ht' : t ∈ Icc a b := ⟨ht.1,ht.2.le⟩
      simp only [he ht', Real.norm_eq_abs, abs_mul, abs_of_nonneg hK,
        abs_of_nonneg (hn t ht'), abs_of_nonneg (hn' t ht'), add_zero]
      exact mul_le_mul_of_nonneg_left (hmaj t ht') hK)
  intro t ht
  apply (hmaj t ht).trans
  simpa [gronwallBound_ε0, Real.norm_eq_abs, abs_of_nonneg (hn' t ht)] using hG t ht

/-- Model trajectories are continuous even for discontinuous controls. -/
theorem solves_continuousOn {n m : ℕ} {F : State n → Control m → State n}
    {u : Input m} {x : ℝ → State n} {T : ℝ≥0} (hs : SolvesThrough F u x T) :
    ContinuousOn x (Icc 0 (T:ℝ)) := by
  let f := fun s => F (x s) ((inputRep u).val s)
  have hf := (hs T ⟨T.2, le_rfl⟩).1
  have hc : ContinuousOn (fun t => ∫ s in (0:ℝ)..t, f s) (Icc 0 T) := by
    simpa [uIcc_of_le T.2] using intervalIntegral.continuousOn_primitive_interval
      (show IntegrableOn f (uIcc 0 T) from by simpa [uIcc_of_le T.2] using hf)
  apply ((continuousOn_const (c := x 0)).add hc).congr
  intro t ht
  change x t = x 0 + ∫ s in (0:ℝ)..t, f s
  rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
  exact (hs t ht).2

/-- Compare two integral trajectories on a common compact interval. `e` is the
pointwise control distance. Its integral enters the bound even for discontinuous inputs. -/
theorem trajectory_comparison {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {x y f g : ℝ → E} {e : ℝ → ℝ} {a b K : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K) (hx : ContinuousOn x (Icc a b)) (hy : ContinuousOn y (Icc a b))
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (he : IntervalIntegrable e volume a b) (hne : ∀ t, 0 ≤ e t)
    (hxI : ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, f s)
    (hyI : ∀ t ∈ Icc a b, y t = y a + ∫ s in a..t, g s)
    (hfield : ∀ᵐ s : ℝ, s ∈ Icc a b → ‖f s - g s‖ ≤ K * (dist (x s) (y s) + e s)) :
    ∀ t ∈ Icc a b, dist (x t) (y t) ≤
      (dist (x a) (y a) + K * ∫ s in a..b, e s) * Real.exp (K*(t-a)) := by
  let D := fun t => dist (x t) (y t)
  have hDc : ContinuousOn D (Icc a b) := by simpa [D, dist_eq_norm] using (hx.sub hy).norm
  apply integral_gronwall hab hDc (fun _ _ => dist_nonneg) hK
      (add_nonneg dist_nonneg (mul_nonneg hK (intervalIntegral.integral_nonneg_of_forall hab hne)))
  intro t ht
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2
  have hft := hf.mono_set hsub
  have hgt := hg.mono_set hsub
  have het := he.mono_set hsub
  have hDt : IntervalIntegrable D volume a t :=
    (hDc.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
  have hM : (∫ s in a..t, ‖f s - g s‖) ≤ K * ((∫ s in a..t, D s) + ∫ s in a..t, e s) := by
    rw [← intervalIntegral.integral_add hDt het, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_ae_restrict ht.1 (hft.sub hgt).norm ((hDt.add het).const_mul _)
    filter_upwards [ae_restrict_of_ae hfield, ae_restrict_mem (μ := volume) measurableSet_Icc] with s hs hst
    exact hs ⟨hst.1, hst.2.trans ht.2⟩
  have heM := intervalIntegral.integral_mono_interval (a:=a) (b:=t) (c:=a) (d:=b)
    le_rfl ht.1 ht.2 (.of_forall hne) he
  have hstep : D t ≤ dist (x a) (y a) + ∫ s in a..t, ‖f s - g s‖ := by
    change dist (x t) (y t) ≤ _
    rw [hxI t ht, hyI t ht, dist_eq_norm, dist_eq_norm]
    calc ‖(x a + ∫ s in a..t, f s) - (y a + ∫ s in a..t, g s)‖
        = ‖(x a-y a) + ∫ s in a..t, f s-g s‖ := by rw [intervalIntegral.integral_sub hft hgt]; congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right (intervalIntegral.norm_integral_le_integral_norm ht.1) _)
  linarith [mul_le_mul_of_nonneg_left heM hK]

end PredictiveMemory.Replay
