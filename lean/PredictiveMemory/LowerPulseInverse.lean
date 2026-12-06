import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.MeanValue

/-! A quantitative right inverse for a rectangular endpoint map on a ball of pulse amplitudes. -/

noncomputable section
open Set Metric
open scoped NNReal
namespace PredictiveMemory.LowerPulse

/-- If a bounded linear right inverse controls the endpoint remainder on the write ball,
the actual nonlinear endpoint map has a Lipschitz section on a ball of targets. -/
theorem endpoint_section {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : E → V) (G : E →L[ℝ] V) (S : V →L[ℝ] E)
    (hGS : ∀ y, G (S y) = y) {ρ R : ℝ} (hρ : 0 ≤ ρ)
    (hR : ‖S‖ * R ≤ ρ / 2)
    (herr : ∀ x ∈ closedBall (0:E) ρ, ∀ y ∈ closedBall (0:E) ρ,
      ‖S ((F x - F 0 - G x) - (F y - F 0 - G y))‖ ≤ ‖x-y‖ / 2) :
    ∃ σ : closedBall (0:V) R → closedBall (0:E) ρ,
      (∀ q, F (σ q) = F 0 + q.val) ∧
      ∀ q q', dist (σ q) (σ q') ≤ 2 * ‖S‖ * dist q q' := by
  let A := closedBall (0:E) ρ
  let B := closedBall (0:V) R
  let e := fun x => F x - F 0 - G x
  have hzero : (0:E) ∈ A := by simpa [A] using hρ
  letI : Nonempty A := ⟨⟨0,hzero⟩⟩
  letI : CompleteSpace A := isClosed_closedBall.isComplete.completeSpace_coe
  let g (q : B) (x : A) : A := ⟨S q.val - S (e x.val), by
    change dist _ (0:E) ≤ ρ
    rw [dist_zero_right]
    have hq : ‖q.val‖ ≤ R := by simpa only [mem_closedBall,dist_zero_right] using (show q.val ∈ closedBall 0 R from q.property)
    have hx : ‖x.val‖ ≤ ρ := by simpa only [mem_closedBall,dist_zero_right] using (show x.val ∈ closedBall 0 ρ from x.property)
    have he : ‖S (e x.val)‖ ≤ ‖x.val‖ / 2 := by
      simpa [e] using herr x.val x.property 0 hzero
    calc
      _ ≤ ‖S q.val‖ + ‖S (e x.val)‖ := norm_sub_le _ _
      _ ≤ ‖S‖ * R + ‖x.val‖ / 2 := add_le_add ((S.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hq (norm_nonneg _))) he
      _ ≤ ρ := by linarith⟩
  let K : ℝ≥0 := 1/2
  have hk (q : B) : ContractingWith K (g q) := by
    refine ⟨by norm_num [K],LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (S q.val - S (e x.val)) (S q.val - S (e y.val)) ≤ (K:ℝ) * dist x.val y.val
    rw [dist_sub_left,dist_eq_norm,dist_eq_norm,← map_sub]
    have hK : (K:ℝ) = 1/2 := by norm_num [K]
    rw [hK,one_div,inv_mul_eq_div]
    exact herr x.val x.property y.val y.property
  let σ (q : B) : A := (hk q).fixedPoint (g q)
  refine ⟨σ,fun q => ?_,fun q q' => ?_⟩
  · have h := congrArg (fun x : A => G x.val) (hk q).fixedPoint_isFixedPt.eq
    change G (S q.val - S (e (σ q).val)) = G (σ q).val at h
    rw [map_sub,hGS,hGS] at h
    dsimp [e] at h
    calc
      _ = F 0 + q.val + (G (σ q).val - (q.val - (F (σ q).val - F 0 - G (σ q).val))) := by abel
      _ = F 0 + q.val := by rw [h,sub_self,add_zero]
  · have h := (hk q).fixedPoint_lipschitz_in_map (hk q') (C:=‖S‖ * dist q q') (fun x => by
      change dist (S q.val - S (e x.val)) (S q'.val - S (e x.val)) ≤ ‖S‖ * dist q.val q'.val
      rw [dist_sub_right,dist_eq_norm,dist_eq_norm,← map_sub]
      exact S.le_opNorm _)
    change dist (σ q) (σ q') ≤ _ at h
    norm_num [K] at h
    linarith
/-- The Hessian estimate on the actual amplitude ball suffices for the quantitative
right inverse.  No derivative hypothesis is needed outside that ball. -/
theorem endpoint_section_of_hessian {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : E → V) (G : E → E →L[ℝ] V) (D : E → E →L[ℝ] (E →L[ℝ] V))
    (S : V →L[ℝ] E) (hGS : ∀ y, G 0 (S y) = y) {ρ R L : ℝ} (hρ : 0 ≤ ρ)
    (hL : 0 ≤ L) (hR : ‖S‖ * R ≤ ρ / 2) (hsmall : ‖S‖*(L*ρ) ≤ 1/2)
    (hF : ∀ x ∈ closedBall (0:E) ρ, HasFDerivWithinAt F (G x) (closedBall 0 ρ) x)
    (hD : ∀ x ∈ closedBall (0:E) ρ, HasFDerivWithinAt G (D x) (closedBall 0 ρ) x)
    (hbound : ∀ x ∈ closedBall (0:E) ρ, ‖D x‖ ≤ L) :
    ∃ σ : closedBall (0:V) R → closedBall (0:E) ρ,
      (∀ q, F (σ q) = F 0 + q.val) ∧
      ∀ q q', dist (σ q) (σ q') ≤ 2 * ‖S‖ * dist q q' := by
  apply endpoint_section F (G 0) S hGS hρ hR
  intro x hx y hy
  have hc := convex_closedBall (0:E) ρ
  have hzero : (0:E) ∈ closedBall 0 ρ := by simpa using hρ
  have h' (z : E) (hz : z ∈ closedBall (0:E) ρ) : ‖G z - G 0‖ ≤ L*ρ := by
    have hg := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le hD hbound hzero hz
    rw [sub_zero] at hg
    exact hg.trans (mul_le_mul_of_nonneg_left (by simpa only [mem_closedBall,dist_zero_right] using hz) hL)
  have h := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le' hF h' hy hx
  have he : F x - F 0 - G 0 x - (F y - F 0 - G 0 y) = F x - F y - G 0 (x-y) := by rw [map_sub]; abel
  rw [he]
  calc
    _ ≤ ‖S‖ * ‖F x - F y - (G 0) (x-y)‖ := S.le_opNorm _
    _ ≤ ‖S‖*(L*ρ) * ‖x-y‖ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ ≤ (1/2:ℝ) * ‖x-y‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
    _ = _ := by ring

end PredictiveMemory.LowerPulse
