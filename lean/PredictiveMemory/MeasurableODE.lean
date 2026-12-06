import PredictiveMemory.EndpointEstimates
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-! Global integral solutions for measurable forcing with a uniform state
Lipschitz constant. The integral operator is a contraction on a finite time
interval after exponential weighting. Uniqueness glues all horizons. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped NNReal Topology
namespace PredictiveMemory.MeasurableODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- An integral solution with a fixed initial state on one finite horizon. -/
structure Path (F : ℝ → E → E) (z : E) (T : ℝ≥0) (x : ℝ → E) : Prop where
  continuousOn : ContinuousOn x (Icc 0 (T:ℝ))
  integrable : IntervalIntegrable (fun s => F s (x s)) volume 0 T
  eqn : ∀ t ∈ Icc 0 (T:ℝ), x t = z + ∫ s in (0:ℝ)..t, F s (x s)

omit [CompleteSpace E] in
theorem Path.initial {F : ℝ → E → E} {z : E} {T : ℝ≥0} {x : ℝ → E}
    (h : Path F z T x) : x 0 = z := by simpa using h.eqn 0 ⟨le_rfl,T.2⟩

omit [CompleteSpace E] in
theorem Path.restrict {F : ℝ → E → E} {z : E} {T S : ℝ≥0} {x : ℝ → E}
    (h : Path F z T x) (hs : S ≤ T) : Path F z S x := by
  have hi : Icc (0:ℝ) (S:ℝ) ⊆ Icc 0 (T:ℝ) := Icc_subset_Icc_right hs
  exact ⟨h.continuousOn.mono hi,h.integrable.mono_set (by
    simpa [uIcc_of_le S.2,uIcc_of_le T.2] using hi),fun t ht => h.eqn t (hi ht)⟩

theorem Path.unique {F : ℝ → E → E} {z : E} {T : ℝ≥0} {x y : ℝ → E}
    (hx : Path F z T x) (hy : Path F z T y) {K : ℝ≥0}
    (hK : ∀ t, LipschitzWith K (F t)) : EqOn x y (Icc 0 (T:ℝ)) := by
  intro t ht
  have h := Replay.trajectory_comparison (e:=fun _ => 0) (show (0:ℝ) ≤ T from T.2) K.2
    hx.continuousOn hy.continuousOn hx.integrable hy.integrable intervalIntegrable_const
    (fun _ => le_rfl) (by simpa [hx.initial] using hx.eqn) (by simpa [hy.initial] using hy.eqn)
    (.of_forall (fun s _ => by simpa [dist_eq_norm] using (hK s).dist_le_mul (x s) (y s))) t ht
  apply dist_le_zero.mp
  simpa [hx.initial,hy.initial] using h

private theorem exp_integral {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (∫ s in (0:ℝ)..t, Real.exp (a*s)) = (Real.exp (a*t)-1)/a := by
  have hd (s : ℝ) : HasDerivAt (fun r => Real.exp (a*r)/a) (Real.exp (a*s)) s := by
    convert ((((hasDerivAt_id s).const_mul a).exp).div_const a) using 1; simp [ha.ne']
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=t)
    (fun s _ => hd s) ((show Continuous (fun s : ℝ => Real.exp (a*s)) by fun_prop).intervalIntegrable 0 t)
  simpa [sub_div] using h

private theorem finite_path (F : ℝ → E → E) (z : E) (T : ℝ≥0) (K : ℝ≥0)
    (hK : ∀ t, LipschitzWith K (F t))
    (hint : ∀ (x : ℝ → E), Continuous x → ∀ t : ℝ≥0,
      IntervalIntegrable (fun s => F s (x s)) volume 0 t) : ∃ x, Path F z T x := by
  let I := Icc (0:ℝ) (T:ℝ)
  let S := C(I,E)
  let a : ℝ := (K:ℝ)+1
  have ha : 0 < a := by dsimp [a]; positivity
  let lift (x : S) (s : ℝ) : E := Real.exp (a*s) • x (projIcc 0 (T:ℝ) T.2 s)
  have lift_c (x : S) : Continuous (lift x) :=
    (show Continuous (fun s : ℝ => Real.exp (a*s)) by fun_prop).smul (x.continuous.comp continuous_projIcc)
  let f (x : S) (s : ℝ) := F s (lift x s)
  have fI (x : S) (t : ℝ≥0) : IntervalIntegrable (f x) volume 0 t := hint _ (lift_c x) t
  let G (x : S) : S := ⟨fun t => Real.exp (-(a*t.val)) • (z + ∫ s in (0:ℝ)..t.val, f x s), by
    have h := intervalIntegral.continuousOn_primitive_interval (f:=f x)
      (show IntegrableOn (f x) (uIcc 0 (T:ℝ)) from by
        rw [uIcc_of_le (show (0:ℝ) ≤ T from T.2)]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le T.2).mp (fI x T))
    rw [uIcc_of_le (show (0:ℝ) ≤ T from T.2)] at h
    have h' : Continuous (fun t : I => ∫ s in (0:ℝ)..t.val, f x s) :=
      continuousOn_iff_continuous_restrict.mp h
    exact (show Continuous (fun t : I => Real.exp (-(a*t.val))) by fun_prop).smul (continuous_const.add h')⟩
  let κ : ℝ≥0 := K/(K+1)
  have hc : ContractingWith κ G := by
    constructor
    · change K/(K+1) < 1
      exact (div_lt_one (by positivity)).2 (by simp)
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      apply (ContinuousMap.dist_le (mul_nonneg κ.2 dist_nonneg)).2
      intro t
      have ht := t.property
      have hle (s : ℝ) :
          ‖f x s - f y s‖ ≤ ((K:ℝ)*dist x y)*Real.exp (a*s) := by
        have hh := (hK s).dist_le_mul (lift x s) (lift y s)
        rw [dist_eq_norm,dist_eq_norm] at hh
        simp only [lift, ← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at hh
        have hxy := ContinuousMap.dist_apply_le_dist (f:=x) (g:=y) (projIcc 0 (T:ℝ) T.2 s)
        rw [dist_eq_norm] at hxy
        change ‖F s (lift x s)-F s (lift y s)‖ ≤ _
        calc _ ≤ _ := hh
             _ ≤ (K:ℝ)*(Real.exp (a*s)*dist x y) := by gcongr
             _ = _ := by ring
      have hi := intervalIntegral.integral_mono_on ht.1
        ((fI x ⟨t.val,ht.1⟩).sub (fI y ⟨t.val,ht.1⟩)).norm
        ((show Continuous (fun s : ℝ => ((K:ℝ)*dist x y)*Real.exp (a*s)) by fun_prop).intervalIntegrable 0 t.val)
        (fun s _ => hle s)
      rw [intervalIntegral.integral_const_mul,exp_integral ha] at hi
      change dist (Real.exp _ • (z + ∫ s in (0:ℝ)..t.val, f x s))
        (Real.exp _ • (z + ∫ s in (0:ℝ)..t.val, f y s)) ≤ _
      rw [dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub, norm_smul,
        Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
        ← intervalIntegral.integral_sub (a:=(0:ℝ)) (b:=t.val) (fI x ⟨t.val,ht.1⟩) (fI y ⟨t.val,ht.1⟩)]
      apply (mul_le_mul_of_nonneg_left ((intervalIntegral.norm_integral_le_integral_norm ht.1).trans hi)
        (Real.exp_pos _).le).trans
      change Real.exp (-(a*t.val)) * ((K:ℝ)*dist x y*((Real.exp (a*t.val)-1)/a)) ≤ ((K:ℝ)/a)*dist x y
      rw [Real.exp_neg]
      have he := Real.exp_pos (a*t.val)
      field_simp [ha.ne', he.ne']
      calc (K:ℝ) * dist x y * (Real.exp (a*t.val)-1)
            ≤ (K:ℝ) * dist x y * Real.exp (a*t.val) :=
              mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (mul_nonneg K.2 dist_nonneg)
           _ = _ := by ring
  let w := hc.fixedPoint G
  refine ⟨lift w,(lift_c w).continuousOn,fI w T,?_⟩
  intro t ht
  have hw := congrArg (fun g : S => g ⟨t,ht⟩) hc.fixedPoint_isFixedPt.eq
  change Real.exp (-(a*t)) • (z + ∫ s in (0:ℝ)..t, f w s) = w ⟨t,ht⟩ at hw
  change Real.exp (a*t) • w (projIcc 0 (T:ℝ) T.2 t) = _
  rw [projIcc_of_mem (show (0:ℝ) ≤ T from T.2) ht,← hw,smul_smul, ← Real.exp_add]
  simp [f]

/-- One global initialized trajectory. The comparison and gluing do not
assume time continuity of F. -/
theorem exists_global (F : ℝ → E → E) (z : E) (K : ℝ≥0)
    (hK : ∀ t, LipschitzWith K (F t))
    (hint : ∀ (x : ℝ → E), Continuous x → ∀ t : ℝ≥0,
      IntervalIntegrable (fun s => F s (x s)) volume 0 t) :
    ∃ x : ℝ → E, x 0 = z ∧ ∀ T : ℝ≥0, Path F z T x := by
  choose paths hp using fun T => finite_path F z T K hK hint
  let x (s : ℝ) := paths s.toNNReal s
  have eqs (T : ℝ≥0) : EqOn x (paths T) (Icc 0 (T:ℝ)) := by
    intro s hs
    have hle : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe).2 hs.2
    exact (hp s.toNNReal).unique ((hp T).restrict hle) hK
      ⟨hs.1,(Real.coe_toNNReal s hs.1).ge⟩
  have path (T : ℝ≥0) : Path F z T x := by
    have he := eqs T
    have hfi (t : ℝ) (ht : t ∈ Icc 0 (T:ℝ)) :
        EqOn (fun s => F s (paths T s)) (fun s => F s (x s)) (uIcc 0 t) := by
      rw [uIcc_of_le ht.1]
      exact fun s hs => congrArg (F s) (he ⟨hs.1,hs.2.trans ht.2⟩).symm
    refine ⟨(hp T).continuousOn.congr he,(hp T).integrable.congr ?_,?_⟩
    · exact (hfi T ⟨T.2,le_rfl⟩).mono uIoc_subset_uIcc
    · intro t ht
      rw [he ht,(hp T).eqn t ht,intervalIntegral.integral_congr (hfi t ht)]
  exact ⟨x,(path 0).initial,path⟩

/-- A continuous driven law may be evaluated on an arbitrary measurable
cube-valued input. Continuity here is a property of the law itself. -/
theorem exists_driven {n m : ℕ} (F : ℝ → State n → Control m → State n)
    (hs : Continuous (fun p : ℝ × State n × Control m => F p.1 p.2.1 p.2.2))
    (K : ℝ≥0) (hK : ∀ s u, LipschitzWith K (fun x => F s x u))
    (z : State n) (u : Input m) :
    ∃ x : ℝ → State n, x 0 = z ∧ ∀ T : ℝ≥0, Path (fun s y => F s y ((inputRep u).val s)) z T x := by
  apply exists_global _ z K (fun t => hK t _)
  intro x hx T
  have hc : cube m = closedBall 0 1 := by
    ext w
    simp [cube,mem_closedBall,pi_norm_le_iff_of_nonneg zero_le_one,Real.norm_eq_abs]
  letI : CompactSpace (Control m) := isCompact_iff_compactSpace.mp
    (show IsCompact (cube m) by rw [hc]; exact isCompact_closedBall _ _)
  let I := Icc (0:ℝ) (T:ℝ)
  have hI : IsCompact I := isCompact_Icc
  have hS := hI.prod ((hI.image hx).prod (isCompact_univ (X:=Control m)))
  obtain ⟨M,hM⟩ := hS.bddAbove_image hs.norm.continuousOn
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le T.2).2
  apply IntegrableOn.of_bound hI.measure_lt_top
    ((hs.measurable.comp (measurable_id.prodMk (hx.measurable.prodMk (inputRep u).property))).aestronglyMeasurable) M
  filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Icc (a:=(0:ℝ)) (b:=(T:ℝ)))] with s hst
  exact hM ⟨(s,x s,(inputRep u).val s),⟨hst,⟨s,hst,rfl⟩,mem_univ _⟩,rfl⟩

theorem exists_solves {n m : ℕ} (F : State n → Control m → State n)
    (hs : Continuous (fun p : State n × Control m => F p.1 p.2))
    (K : ℝ≥0) (hK : ∀ u, LipschitzWith K (fun x => F x u))
    (z : State n) (u : Input m) : ∃ x, x 0 = z ∧ Solves F u x := by
  obtain ⟨x,hx,h⟩ := exists_driven (fun _ => F) (hs.comp continuous_snd) K (fun _ => hK) z u
  refine ⟨x,hx,fun T t ht => ?_⟩
  have ht' := h ⟨t,ht.1⟩
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mp ht'.integrable,?_⟩
  rw [hx]
  simpa only [intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc] using (h T).eqn t ht

end PredictiveMemory.MeasurableODE
