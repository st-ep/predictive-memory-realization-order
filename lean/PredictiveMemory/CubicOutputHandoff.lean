import PredictiveMemory.FiniteOrders
import PredictiveMemory.BPhysicalTransfer

/-! The current physical output gives a continuous scalar message whenever
the unnormalized score has the exponential restart estimate. This avoids a
separate continuity proof for the internal-label integrals at a fixed cut. -/
noncomputable section
open Set Real
open scoped NNReal
namespace PredictiveMemory.CubicExperiment

/-- A score close to a physical output can use that output as its scalar
message at every cut. This costs a second physical approximation error.
The decoder runs the fixed score on the incoming future from rest. -/
theorem physical_output_handoff {n : ℕ} (P : Ensemble n 1) {Y : Input 1 → ℝ≥0 → ℝ}
    {D err h a : ℝ} (hD : 0 < D) (ha : 0 ≤ a) (hp : BPhysical.Approximates P Y D err)
    (hcut : ∀ (T : ℝ≥0) (x : Past 1 T) (v : Input 1) (t : ℝ≥0),
      |exp (-a*t)*Y (concat T x v) T + Y v t - Y (concat T x v) (T+t)| ≤ h) :
    StaticFeasible P ((h+2*err)/D) 1 := by
  obtain ⟨Z,hZ⟩ := ensemble_exact_online P
  have exact_read (u : Input 1) (t : ℝ≥0) : Z.readout (Z.trajectory u t) = output P u t := by
    apply sub_eq_zero.mp
    exact abs_nonpos_iff.mp (hZ u t)
  let E := fun T (x : Past 1 T) (_ : Fin 1) => Z.readout (Z.code T x)
  let G := fun (q : State 1) (v : Input 1) (t : ℝ≥0) => exp (-a*t)*q 0 + Y v t / D
  refine ⟨E,G,?_,?_,?_⟩
  · intro T x τ hτ
    obtain ⟨ρ,hρ,h⟩ := Metric.continuousAt_iff.mp (Z.continuous_readout.continuousAt (x:=Z.code T x)) τ hτ
    obtain ⟨κ,hκ,h'⟩ := Z.code_continuous T x hρ
    refine ⟨κ,hκ,fun y hy => (dist_pi_lt_iff hτ).mpr (fun _ => ?_)⟩
    have hd : dist (Z.code T y) (Z.code T x) < ρ := (dist_comm _ _).trans_lt (h' y hy)
    exact (dist_comm _ _).trans_lt (h hd)
  · intro v t
    exact ((continuous_const.mul (continuous_apply (0:Fin 1))).add continuous_const).continuousOn
  · intro T x v t
    let u := concat T x v
    have he : Z.readout (Z.code T x) = output P u T := by
      rw [← Z.afterCut_zero T x v]
      simpa only [Predictor.afterCut,add_zero] using exact_read u T
    let e := exp (-a*t)
    have he0 : 0 ≤ e := (exp_pos _).le
    have he1 : e ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) t.2)
    have hm : |e*(D*output P u T - Y u T)| ≤ err := by
      rw [abs_mul, abs_of_nonneg he0]
      exact (mul_le_of_le_one_left (abs_nonneg _) he1).trans (hp u T)
    have h₁ := hcut T x v t
    have h₂ := hp u (T+t)
    have hbudget : |e*(D*output P u T)+Y v t-D*output P u (T+t)| ≤ h+2*err := by
      calc
        _ = |e*(D*output P u T-Y u T) + (e*Y u T+Y v t-Y u (T+t)) +
              (Y u (T+t)-D*output P u (T+t))| := by congr 1; ring
        _ ≤ _ := by
          apply (abs_add_le _ _).trans
          have hA := (abs_add_le _ _).trans (add_le_add hm h₁)
          have hB : |Y u (T+t)-D*output P u (T+t)| ≤ err := by rwa [abs_sub_comm]
          exact (add_le_add hA hB).trans_eq (by ring)
    change |e*Z.readout (Z.code T x) + Y v t/D - output P u (T+t)| ≤ _
    rw [he, show e*output P u T+Y v t/D-output P u (T+t) =
        (e*(D*output P u T)+Y v t-D*output P u (T+t))/D by field_simp,
      abs_div, abs_of_pos hD]
    exact (div_le_div_iff_of_pos_right hD).mpr hbudget

end PredictiveMemory.CubicExperiment
