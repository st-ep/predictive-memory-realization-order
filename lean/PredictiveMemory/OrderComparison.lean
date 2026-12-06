import PredictiveMemory.PredictorODE
import PredictiveMemory.Consequences

/-! A reachable predictor state is a continuous handoff across all cuts.
Continuations are obtained by concatenation with a history reaching the state. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal Topology

namespace PredictiveMemory
namespace Predictor

def code {r m : ℕ} (Z : Predictor r m) (T : ℝ≥0) (a : Past m T) : State r :=
  Z.trajectory (inputOf (pastRep a)) T

theorem code_continuous {r m : ℕ} (Z : Predictor r m) (T : ℝ≥0) (a : Past m T)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b, pastDist a b < δ → dist (Z.code T a) (Z.code T b) < η := by
  obtain ⟨C, hC, h⟩ := Replay.local_endpoint_stability Z (pastRep a) T
  refine ⟨min 1 η / C, div_pos (lt_min zero_lt_one hη) hC, ?_⟩
  intro b hb
  have he : (∫ s in (0:ℝ)..(T:ℝ), dist ((pastRep a).val s) ((pastRep b).val s)) =
      pastDist a b := by
    rw [intervalIntegral.integral_of_le (show (0:ℝ) ≤ (T:ℝ) from T.2), ← integral_Icc_eq_integral_Ioc]
    rfl
  specialize h (pastRep b)
  dsimp only at h
  rw [he] at h
  have hsmall : C * pastDist a b < min 1 η := by
    rw [mul_comm]; exact (lt_div_iff₀ hC).mp hb
  exact (h (hsmall.trans_le (min_le_left _ _))).trans_lt (hsmall.trans_le (min_le_right _ _))

def afterCut {r m : ℕ} (Z : Predictor r m) (T : ℝ≥0) (a : Past m T)
    (v : Input m) (s : ℝ) := Z.trajectory (concat T a v) ((T:ℝ) + s)

theorem afterCut_zero {r m : ℕ} (Z : Predictor r m) (T : ℝ≥0) (a : Past m T) (v : Input m) :
    Z.afterCut T a v 0 = Z.code T a := by
  simp only [afterCut, add_zero, code, concat]
  apply Replay.common_future_eq Z _ _ le_rfl T.2
  · rw [Z.initial, Z.initial]
  · rw [← ae_restrict_iff' measurableSet_Icc, ← restrict_Ico_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ico
      (a := (0:ℝ)) (b := (T:ℝ)))] with s hs
    exact if_pos hs.2

/-- Integral solutions on the future's clock can start at different cuts. -/
structure FuturePath {r m : ℕ} (Z : Predictor r m) (v : Input m) (t : ℝ≥0)
    (x : ℝ → State r) : Prop where
  continuousOn : ContinuousOn x (Icc 0 (t:ℝ))
  integrable : IntervalIntegrable (fun s => Z.field (x s) ((inputRep v).val s)) volume 0 t
  eqn : ∀ b ∈ Icc 0 (t:ℝ), x b = x 0 + ∫ s in (0:ℝ)..b, Z.field (x s) ((inputRep v).val s)

theorem afterCut_solves {r m : ℕ} (Z : Predictor r m) (T : ℝ≥0) (a : Past m T)
    (v : Input m) (t : ℝ≥0) : Z.FuturePath v t (Z.afterCut T a v) := by
  let u := concatRaw T a v
  let y := Z.trajectory (inputOf u)
  let f := fun s => Z.field (y s) (u.val s)
  let g := fun s => Z.field (Z.afterCut T a v s) ((inputRep v).val s)
  have hem (s : ℝ) (hs : 0 ≤ s) : f ((T:ℝ)+s) = g s := by
    simp [f,g,y,u,afterCut,concat,concatRaw,Set.piecewise,not_lt.mpr (le_add_of_nonneg_right hs)]
  obtain ⟨hint, hsol⟩ := Replay.raw_solution Z u T.2 (le_add_of_nonneg_right t.2)
  have hshift : IntervalIntegrable (fun s => f ((T:ℝ)+s)) volume 0 t := by
    simpa [add_comm] using (show IntervalIntegrable f volume T ((T:ℝ)+t) from hint).comp_add_right (T:ℝ)
  refine ⟨?_, hshift.congr ?_, ?_⟩
  · apply (Replay.solves_continuousOn (Z.solves (concat T a v) (T+t))).comp
        (f := fun s : ℝ => (T:ℝ)+s) (by fun_prop)
    intro s hs
    exact ⟨add_nonneg T.2 hs.1, add_le_add_right hs.2 _⟩
  · intro s hs
    exact hem s ((uIoc_of_le (show (0:ℝ) ≤ (t:ℝ) from t.2)) ▸ hs).1.le
  · intro b hb
    have eqi : (∫ s in (0:ℝ)..b, f ((T:ℝ)+s)) = ∫ s in (0:ℝ)..b, g s := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hb.1]
      exact fun s hs => hem s hs.1
    rw [intervalIntegral.integral_comp_add_left, add_zero] at eqi
    change y ((T:ℝ)+b) = y ((T:ℝ)+0) + ∫ s in (0:ℝ)..b, g s
    rw [add_zero, ← eqi]
    exact hsol _ ⟨le_add_of_nonneg_right hb.1, add_le_add_right hb.2 _⟩

/-- The Grönwall constant uses only the reference path on this finite horizon.
The comparison path may be reached at an entirely different cut. -/
theorem FuturePath.endpoint_bound {r m : ℕ} {Z : Predictor r m} {v : Input m} {t : ℝ≥0}
    {x : ℝ → State r} (hx : Z.FuturePath v t x) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y, Z.FuturePath v t y → C * dist (x 0) (y 0) < 1 →
      dist (x t) (y t) ≤ C * dist (x 0) (y 0) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hx.continuousOn.norm
  obtain ⟨K,hK⟩ := Replay.uniform_ball Z (M+1)
  let C := Real.exp ((K:ℝ)*t)
  have hC : 1 ≤ C := Real.one_le_exp (mul_nonneg K.2 t.2)
  refine ⟨C,hC,?_⟩
  intro y hy hsmall
  have hinit : dist (x 0) (y 0) < 1 :=
    lt_of_le_of_lt (le_mul_of_one_le_left dist_nonneg hC) hsmall
  apply Replay.no_first_exit (D := fun s => dist (x s) (y s)) t.2
    (by simpa [dist_eq_norm] using (hx.continuousOn.sub hy.continuousOn).norm) hinit hsmall
  intro b hb hnear
  have hsub := Icc_subset_Icc_right (a:=(0:ℝ)) hb.2
  have husub : uIcc 0 b ⊆ uIcc 0 (t:ℝ) := by simpa [uIcc_of_le hb.1, uIcc_of_le t.2] using hsub
  have hfield (s : ℝ) (hs : s ∈ Icc 0 b) :
      ‖Z.field (x s) ((inputRep v).val s) - Z.field (y s) ((inputRep v).val s)‖ ≤
        (K:ℝ) * (dist (x s) (y s) + 0) := by
    have hxm : ‖x s‖ ≤ M := hM ⟨s,hsub hs,rfl⟩
    have hdist := hnear s hs
    have htri := dist_triangle (y s) (x s) 0
    rw [dist_zero_right,dist_zero_right,dist_comm (y s) (x s)] at htri
    simpa using hK (x s) (y s) (by linarith) (by linarith) ((inputRep v).val s) ((inputRep v).val s)
  have hh := Replay.trajectory_comparison (e := fun _ => 0) hb.1 K.2
    (hx.continuousOn.mono hsub) (hy.continuousOn.mono hsub)
    (hx.integrable.mono_set husub) (hy.integrable.mono_set husub) intervalIntegrable_const
    (fun _ => le_rfl) (fun s hs => hx.eqn s (hsub hs)) (fun s hs => hy.eqn s (hsub hs))
    (.of_forall hfield) b ⟨hb.1,le_rfl⟩
  simp only [intervalIntegral.integral_zero, mul_zero, add_zero, sub_zero] at hh
  rw [mul_comm]
  exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hb.2 K.2)) dist_nonneg)

private def reachCut {r m : ℕ} (Z : Predictor r m) {q : State r} (h : q ∈ attainable Z.code) :=
  h.choose
private def reachPast {r m : ℕ} (Z : Predictor r m) {q : State r} (h : q ∈ attainable Z.code) :
    Past m (Z.reachCut h) := h.choose_spec.choose

open Classical in
private def restartState {r m : ℕ} (Z : Predictor r m) (v : Input m) (s : ℝ) (q : State r) : State r :=
  if h : q ∈ attainable Z.code then Z.afterCut (Z.reachCut h) (Z.reachPast h) v s else 0

private theorem restart_zero {r m : ℕ} (Z : Predictor r m) (v : Input m) {q : State r}
    (h : q ∈ attainable Z.code) : Z.restartState v 0 q = q := by
  simpa [restartState,h,afterCut_zero,reachCut,reachPast] using h.choose_spec.choose_spec

private theorem restart_path {r m : ℕ} (Z : Predictor r m) (v : Input m) (t : ℝ≥0)
    {q : State r} (h : q ∈ attainable Z.code) : Z.FuturePath v t (fun s => Z.restartState v s q) := by
  simpa only [restartState, dif_pos h] using Z.afterCut_solves (Z.reachCut h) (Z.reachPast h) v t

theorem static_of_online {n m r : ℕ} {P : Ensemble n m} {ε : ℝ}
    (hf : OnlineFeasible P ε r) : StaticFeasible P ε r := by
  obtain ⟨Z,hZ⟩ := hf
  refine ⟨Z.code, fun q v t => Z.readout (Z.restartState v t q),
    fun T a η hη => Z.code_continuous T a hη, ?_, ?_⟩
  · intro v t
    apply Z.continuous_readout.comp_continuousOn
    intro q hq
    rw [Metric.continuousWithinAt_iff]
    obtain ⟨C,hC,hbound⟩ := (Z.restart_path v t hq).endpoint_bound
    have hpos : 0 < C := by linarith
    intro η hη
    refine ⟨min 1 η / C, div_pos (lt_min zero_lt_one hη) hpos, ?_⟩
    intro q' hq' hd
    have hs : C * dist q q' < min 1 η := by
      rw [dist_comm, mul_comm]; exact (lt_div_iff₀ hpos).mp hd
    have hh := hbound _ (Z.restart_path v t hq')
    simp only [restart_zero Z v hq,restart_zero Z v hq'] at hh
    rw [dist_comm]
    exact (hh (hs.trans_le (min_le_left _ _))).trans_lt (hs.trans_le (min_le_right _ _))
  · intro T a v t
    have hq : Z.code T a ∈ attainable Z.code := ⟨T,a,rfl⟩
    obtain ⟨C,_,hbound⟩ := (Z.restart_path v t hq).endpoint_bound
    specialize hbound _ (Z.afterCut_solves T a v t)
    simp only [restart_zero Z v hq, afterCut_zero, dist_self, mul_zero] at hbound
    dsimp only
    rw [dist_le_zero.mp (hbound zero_lt_one)]
    exact hZ (concat T a v) (T+t)

end Predictor

theorem staticOrder_le_onlineOrder {n m : ℕ} (P : Ensemble n m) (ε : ℝ) :
    staticOrder P ε ≤ onlineOrder P ε := by
  apply le_sInf
  rintro _ ⟨r,hr,rfl⟩
  exact sInf_le ⟨r,Predictor.static_of_online hr,rfl⟩

end PredictiveMemory
