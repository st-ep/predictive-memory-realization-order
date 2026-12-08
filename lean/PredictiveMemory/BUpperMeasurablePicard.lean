import PredictiveMemory.BUpperVectorIntegral
import PredictiveMemory.BUpperVectorLimit
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

/-! Picard iteration for finite-dimensional complex parameters and bounded measurable time dependence. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal
namespace PredictiveMemory.Cubic

private theorem holomorphic_picard_path {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {W : Set V} (hW : IsOpen W)
    (A : V → C(unitInterval,E) → C(unitInterval,E)) (c : E) {r : ℝ} (hr : 0 ≤ r)
    {K : ℝ≥0} (hK : K < 1)
    (hm : ∀ p ∈ W, MapsTo (A p) (closedBall (.const _ c) r) (closedBall (.const _ c) r))
    (hl : ∀ p ∈ W, LipschitzOnWith K (A p) (closedBall (.const _ c) r))
    (ha : ∀ y : V → C(unitInterval,E), (∀ p ∈ W, y p ∈ closedBall (.const _ c) r) →
      (∀ t, DifferentiableOn ℂ (fun p => y p t) W) →
      ∀ t, DifferentiableOn ℂ (fun p => A p (y p) t) W) :
    ∃ y : V → C(unitInterval,E), (∀ t, DifferentiableOn ℂ (fun p => y p t) W) ∧
      ∀ p ∈ W, y p ∈ closedBall (.const _ c) r ∧ A p (y p) = y p := by
  classical
  let x : C(unitInterval,E) := .const _ c
  let B := closedBall x r
  let x₀ : B := ⟨x,mem_closedBall_self hr⟩
  letI : Nonempty B := ⟨x₀⟩
  letI : CompleteSpace B := isClosed_closedBall.isComplete.completeSpace_coe
  let T (p : V) (hp : p ∈ W) (b : B) : B := ⟨A p b.val,hm p hp b.property⟩
  have hc (p : V) (hp : p ∈ W) : ContractingWith K (T p hp) :=
    ⟨hK,LipschitzWith.of_dist_le_mul fun b d => (hl p hp).dist_le_mul _ b.property _ d.property⟩
  let y (p : V) := if hp : p ∈ W then ((hc p hp).fixedPoint (T p hp)).val else x
  let g (k : ℕ) (p : V) := (A p)^[k] x
  have gm (k : ℕ) (p : V) (hp : p ∈ W) : g k p ∈ B :=
    (hm p hp).iterate k x₀.property
  have ga (k : ℕ) (t : unitInterval) : DifferentiableOn ℂ (fun p => g k p t) W := by
    induction k generalizing t with
    | zero => change DifferentiableOn ℂ (fun _ : V => c) W; exact differentiableOn_const c
    | succ k ih => simpa only [g,Function.iterate_succ_apply'] using ha (g k) (gm k) ih t
  refine ⟨y,fun t => ?_,fun p hp => ?_⟩
  · have hlim : TendstoUniformlyOn (fun k p => g k p t) (fun p => y p t) atTop W := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hzero := (tendsto_pow_atTop_nhds_zero_of_lt_one K.coe_nonneg (show (K:ℝ) < 1 from hK)).const_mul r
      have hev : ∀ᶠ k : ℕ in atTop, r*(K:ℝ)^k < ε := by
        apply (tendsto_order.mp (by simpa only [mul_zero] using hzero)).2 _ hε
      filter_upwards [hev] with k hk p hp
      let s := (hc p hp).fixedPoint (T p hp)
      have hiter (j : ℕ) : ((T p hp)^[j] x₀).val = g j p := by induction j with
        | zero => rfl
        | succ j hj => simpa only [g,Function.iterate_succ_apply',T] using congrArg (A p) hj
      have hs : (T p hp)^[k] s = s := (hc p hp).fixedPoint_isFixedPt.iterate k
      have h := ((hc p hp).toLipschitzWith.iterate k).dist_le_mul s x₀
      rw [hs] at h
      change dist s.val ((T p hp)^[k] x₀).val ≤ _ at h
      rw [hiter] at h
      have hdist : dist s x₀ ≤ r := s.property
      simp only [y,dif_pos hp]
      calc
        dist (s.val t) (g k p t) ≤ dist s.val (g k p) := ContinuousMap.dist_apply_le_dist t
        _ ≤ _ := h
        _ ≤ r*(K:ℝ)^k := by rw [mul_comm r,NNReal.coe_pow]; gcongr
        _ < _ := hk
    exact uniform_limit_holomorphic hW _ _ (fun k => ga k t) hlim
  · simp only [y,dif_pos hp]
    exact ⟨Subtype.prop _,congrArg Subtype.val (hc p hp).fixedPoint_isFixedPt.eq⟩


/-- A bounded measurable field on one rescaled time cell. An arbitrary complex
analytic initial family may be carried into the cell. All solutions below
satisfy the integral equation at every time in the closed cell. -/
theorem measurable_picard_cell_unique {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {W : Set V} (hW : IsOpen W) (c : E) {r M d : ℝ}
    (hM : 0 ≤ M) (hd : 0 ≤ d) (hsize : d + M ≤ r) {K : ℝ≥0} (hK : K < 1)
    (init : V → E) (hi : DifferentiableOn ℂ init W) (hic : ∀ p ∈ W, dist (init p) c ≤ d)
    (F : V → ℝ → E → E)
    (hm : ∀ p ∈ W, ∀ y : ℝ → E, Continuous y → (∀ s, y s ∈ closedBall c r) →
      AEStronglyMeasurable (fun s => F p s (y s)) volume)
    (holo : ∀ s, DifferentiableOn ℂ (fun v : V × E => F v.1 s v.2) (W ×ˢ closedBall c r))
    (hb : ∀ p ∈ W, ∀ s x, x ∈ closedBall c r → ‖F p s x‖ ≤ M)
    (hl : ∀ p ∈ W, ∀ s, LipschitzOnWith K (F p s) (closedBall c r)) :
    ∃ Y : V → C(unitInterval,E), (∀ t, DifferentiableOn ℂ (fun p => Y p t) W) ∧
      (∀ p ∈ W, ∀ t : unitInterval, dist (Y p t) c ≤ r ∧
        Y p t = init p + ∫ s in (0:ℝ)..t.val, F p s (Y p (projIcc 0 1 zero_le_one s))) ∧
      ∀ p ∈ W, ∀ y : C(unitInterval,E), (∀ t, dist (y t) c ≤ r ∧
        y t = init p + ∫ s in (0:ℝ)..t.val, F p s (y (projIcc 0 1 zero_le_one s))) → Y p = y := by
  classical
  have hr : 0 ≤ r := (add_nonneg hd hM).trans hsize
  let clip := projIcc (0:ℝ) 1 zero_le_one
  let B := closedBall (ContinuousMap.const unitInterval c) r
  have eval_mem (y : C(unitInterval,E)) (hy : y ∈ B) (s : ℝ) : y (clip s) ∈ closedBall c r :=
    (ContinuousMap.dist_apply_le_dist (f:=y) (g:=.const _ c) (clip s)).trans hy
  let H (p : V) (y : C(unitInterval,E)) (s : ℝ) := if p ∈ W ∧ y ∈ B then F p s (y (clip s)) else 0
  have hmeas (p y) : AEStronglyMeasurable (H p y) volume := by
    by_cases h : p ∈ W ∧ y ∈ B
    · simpa only [H,if_pos h] using hm p h.1 _ (y.continuous.comp continuous_projIcc) (eval_mem y h.2)
    · simpa only [H,if_neg h] using (aestronglyMeasurable_const (μ:=volume) (b:=(0:E)))
  have hbound (p y s) : ‖H p y s‖ ≤ M := by
    by_cases h : p ∈ W ∧ y ∈ B
    · simpa only [H,if_pos h] using hb p h.1 s _ (eval_mem y h.2 s)
    · simpa only [H,if_neg h,norm_zero] using hM
  have hI (p y a b) : IntervalIntegrable (H p y) volume a b := by
    rw [intervalIntegrable_iff]
    exact Integrable.mono' (integrableOn_const (hs:=measure_Ioc_lt_top.ne)) (hmeas p y).restrict
      (.of_forall fun s => hbound p y s)
  let A (p : V) (y : C(unitInterval,E)) : C(unitInterval,E) :=
    ⟨fun t => init p + ∫ s in (0:ℝ)..t.val, H p y s,
      continuous_const.add ((intervalIntegral.continuous_primitive (hI p y) 0).comp continuous_subtype_val)⟩
  have cost {f : ℝ → E} {D : ℝ} (hD : 0 ≤ D) (hf : ∀ s, ‖f s‖ ≤ D) (t : unitInterval) :
      ‖∫ s in (0:ℝ)..t.val, f s‖ ≤ D := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => hf s)).trans
    exact mul_le_of_le_one_right hD (by simpa [abs_of_nonneg t.property.1] using t.property.2)
  have hmap (p : V) (hp : p ∈ W) : MapsTo (A p) B B := by
    intro y _
    apply (ContinuousMap.dist_le hr).2
    intro t
    change dist (init p + ∫ s in (0:ℝ)..t.val, H p y s) c ≤ r
    apply (dist_triangle _ (init p) _).trans
    simpa only [dist_eq_norm,add_sub_cancel_left] using
      (add_le_add (cost hM (hbound p y) t) (hic p hp)).trans (by linarith : M+d ≤ r)
  have hcontract (p : V) (hp : p ∈ W) : LipschitzOnWith K (A p) B := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    apply (ContinuousMap.dist_le (mul_nonneg K.coe_nonneg dist_nonneg)).2
    intro t
    change dist (init p + _) (init p + _) ≤ _
    rw [dist_add_left,dist_eq_norm,← intervalIntegral.integral_sub (hI p y 0 t.val) (hI p z 0 t.val)]
    apply cost (mul_nonneg K.coe_nonneg dist_nonneg) _ t
    intro s
    change ‖H p y s - H p z s‖ ≤ _
    rw [← dist_eq_norm]
    simp only [H,if_pos (And.intro hp hy),if_pos (And.intro hp hz)]
    exact ((hl p hp s).dist_le_mul _ (eval_mem y hy s) _ (eval_mem z hz s)).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist (clip s)) K.coe_nonneg)
  have hA (y : V → C(unitInterval,E)) (hy : ∀ p ∈ W, y p ∈ B)
      (ha : ∀ t, DifferentiableOn ℂ (fun p => y p t) W) (t : unitInterval) :
      DifferentiableOn ℂ (fun p => A p (y p) t) W := by
    change DifferentiableOn ℂ (fun p => init p + ∫ s in (0:ℝ)..t.val, H p (y p) s) W
    simp_rw [intervalIntegral.integral_of_le t.property.1]
    apply hi.add
    apply vector_holomorphic_integral _ hW _ (fun p => (hmeas p (y p)).restrict) _ (fun p _ s => hbound p (y p) s)
    intro s
    have hv := (holo s).comp (differentiableOn_id.prodMk (ha (clip s)))
      (fun p hp => ⟨hp,eval_mem _ (hy p hp) s⟩)
    exact hv.congr (fun p hp => if_pos ⟨hp,hy p hp⟩)
  obtain ⟨Y,hY,hfix⟩ := holomorphic_picard_path hW A c hr hK hmap hcontract hA
  refine ⟨Y,hY,?_,?_⟩
  · intro p hp t
    obtain ⟨hy,he⟩ := hfix p hp
    refine ⟨(ContinuousMap.dist_apply_le_dist (f:=Y p) (g:=.const _ c) t).trans hy,?_⟩
    have hyB : Y p ∈ B := hy
    simpa only [A,H,ContinuousMap.coe_mk,if_pos (And.intro hp hyB)] using congrArg (fun y : C(unitInterval,E) => y t) he.symm
  · intro p hp y hy
    have hyB : y ∈ B := (ContinuousMap.dist_le hr).2 (fun t => (hy t).1)
    have hyfix : A p y = y := by
      ext t
      simpa only [A,H,ContinuousMap.coe_mk,if_pos (And.intro hp hyB)] using ((hy t).2).symm
    obtain ⟨hYB,hYfix⟩ := hfix p hp
    have hdist := (hcontract p hp).dist_le_mul (Y p) hYB y hyB
    rw [hYfix,hyfix] at hdist
    apply dist_le_zero.mp
    have hK' : (K:ℝ) < 1 := by exact_mod_cast hK
    by_contra! he
    exact (mul_lt_of_lt_one_left he hK').not_ge hdist

/-- Existence of the analytic family on a bounded measurable time cell. -/
theorem measurable_picard_cell {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {W : Set V} (hW : IsOpen W) (c : E) {r M d : ℝ}
    (hM : 0 ≤ M) (hd : 0 ≤ d) (hsize : d + M ≤ r) {K : ℝ≥0} (hK : K < 1)
    (init : V → E) (hi : DifferentiableOn ℂ init W) (hic : ∀ p ∈ W, dist (init p) c ≤ d)
    (F : V → ℝ → E → E)
    (hm : ∀ p ∈ W, ∀ y : ℝ → E, Continuous y → (∀ s, y s ∈ closedBall c r) →
      AEStronglyMeasurable (fun s => F p s (y s)) volume)
    (holo : ∀ s, DifferentiableOn ℂ (fun v : V × E => F v.1 s v.2) (W ×ˢ closedBall c r))
    (hb : ∀ p ∈ W, ∀ s x, x ∈ closedBall c r → ‖F p s x‖ ≤ M)
    (hl : ∀ p ∈ W, ∀ s, LipschitzOnWith K (F p s) (closedBall c r)) :
    ∃ Y : V → C(unitInterval,E), (∀ t, DifferentiableOn ℂ (fun p => Y p t) W) ∧
      ∀ p ∈ W, ∀ t : unitInterval, dist (Y p t) c ≤ r ∧
        Y p t = init p + ∫ s in (0:ℝ)..t.val, F p s (Y p (projIcc 0 1 zero_le_one s)) := by
  obtain ⟨Y,hY,hsol,_⟩ := measurable_picard_cell_unique hW c hM hd hsize hK init hi hic F hm holo hb hl
  exact ⟨Y,hY,hsol⟩

end PredictiveMemory.Cubic
