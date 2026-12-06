import PredictiveMemory.LowerPulseProgram

/-! The mixed time derivative of a chronological sequence of genuine polynomial
flows equals the ordered word of directional derivatives on the observable. -/

noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
namespace PredictiveMemory.LowerPulse

private theorem linear_restriction {E V K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup K] [NormedSpace ℂ K]
    [CompleteSpace V] (J : K →L[ℂ] E) {F : E → V} (ha : AnalyticAt ℂ F 0) (m : ℕ) (u : Fin m → K) :
    iteratedFDeriv ℂ m (F ∘ J) 0 u = iteratedFDeriv ℂ m F 0 (fun i => J (u i)) := by
  obtain ⟨U,hU,hF⟩ := (ha.contDiffAt (n:=(m:ℕ))).contDiffOn le_rfl (by simp)
  obtain ⟨O,hOU,hO,h0⟩ := _root_.mem_nhds_iff.mp hU
  have hpre := hO.preimage J.continuous
  have hz : J 0 ∈ O := by simpa using h0
  have h := J.iteratedFDerivWithin_comp_right (hF.mono hOU) hO.uniqueDiffOn hpre.uniqueDiffOn hz (i:=m) le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ hpre hz,iteratedFDerivWithin_of_isOpen _ hO hz] at h
  simp [h]

private theorem mixed_last {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup K] [NormedSpace ℂ K] {F : E → ℂ} (ha : AnalyticAt ℂ F 0)
    (J : K →L[ℂ] E) (v : E) {G : K → ℂ}
    (he : (fun a => fderiv ℂ F (J a) v) =ᶠ[𝓝 0] G) {m : ℕ} (u : Fin m → K) :
    iteratedFDeriv ℂ (m+1) F 0 (Fin.snoc (fun j => J (u j)) v) = iteratedFDeriv ℂ m G 0 u := by
  rw [iteratedFDeriv_succ_apply_right,Fin.init_snoc,Fin.snoc_last]
  let L := ContinuousLinearMap.apply ℂ ℂ v
  have H := L.iteratedFDeriv_comp_left (ha.fderiv.contDiffAt (n:=(m:ℕ))) (i:=m) le_rfl
  have hL : AnalyticAt ℂ (L ∘ fderiv ℂ F) 0 := (L.analyticAt _).comp ha.fderiv
  have hR := linear_restriction J hL m u
  rw [H] at hR
  have heq := (he.iteratedFDeriv ℂ m).self_of_nhds
  exact hR.symm.trans (congrArg (fun A => A u) heq)

abbrev Times (q : ℕ) := Fin q → ℂ

def prefixInclude (q : ℕ) : Times q →L[ℂ] Times (q+1) :=
  ContinuousLinearMap.pi (Fin.lastCases 0 (fun i => ContinuousLinearMap.proj i))

@[simp] theorem prefixInclude_castSucc {q : ℕ} (x : Times q) (i : Fin q) :
    prefixInclude q x i.castSucc = x i := by simp [prefixInclude]
@[simp] theorem prefixInclude_last {q : ℕ} (x : Times q) :
    prefixInclude q x (Fin.last q) = 0 := by simp [prefixInclude]

def wordEnd {n : ℕ} {α : Type*} (flow : α → (ℂ × (Fin n → ℂ)) → (Fin n → ℂ))
    (x : Fin n → ℂ) : (w : List α) → Times w.length → (Fin n → ℂ)
  | [], _ => x
  | a::w, t => flow a (t (Fin.last w.length),wordEnd flow x w (fun i => t i.castSucc))

def lieWord {n : ℕ} {α : Type*} (Q : α → Fin n → MvPolynomial (Fin n) ℝ) :
    List α → ((Fin n → ℂ) → ℂ) → (Fin n → ℂ) → ℂ
  | [], f => f
  | a::w, f => lieWord Q w (fun x => fderiv ℂ f x (fieldValue (Q a) x))

private theorem fieldValue_analytic {n : ℕ} (Q : Fin n → MvPolynomial (Fin n) ℝ) (x : Fin n → ℂ) :
    AnalyticAt ℂ (fieldValue Q) x := by
  apply analyticAt_pi_iff.mpr; intro j
  change AnalyticAt ℂ (fun y : Fin n → ℂ => MvPolynomial.eval₂ (algebraMap ℝ ℂ) y (Q j)) x
  simp_rw [MvPolynomial.eval₂_eq']
  apply Finset.analyticAt_fun_sum; intro e _
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_prod; intro i _
  exact ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin n => ℂ) i).analyticAt _).pow _

private theorem word_zero_analytic {n : ℕ} {α : Type*} {Q : α → Fin n → MvPolynomial (Fin n) ℝ}
    {R δ M : ℝ} (charts : ∀ a, PulseChart (Q a) R δ M) (hδ : 0 < δ)
    {x : Fin n → ℂ} (hx : ‖x‖ < R/2) (w : List α) :
    let run := wordEnd (fun a => (charts a).flow) x w
    run 0 = x ∧ AnalyticAt ℂ run 0 := by
  induction w with
  | nil => exact ⟨rfl,analyticAt_const⟩
  | cons a w ih =>
    let prior := wordEnd (fun j => (charts j).flow) x w
    have h₀ : prior 0 = x := ih.1
    refine ⟨?_,?_⟩
    · change (charts a).flow (0,prior 0) = x
      rw [h₀,(charts a).flow_zero hδ hx]
    · let P : Times (w.length+1) →L[ℂ] Times w.length :=
        ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj i.castSucc)
      have ha : AnalyticAt ℂ prior (P 0) := by simpa using ih.2
      have hprior : AnalyticAt ℂ (prior ∘ P) 0 := ha.comp (P.analyticAt _)
      let arg := fun t : Times (w.length+1) => (t (Fin.last w.length), prior (P t))
      have harg : AnalyticAt ℂ arg 0 :=
        ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin (w.length+1) => ℂ) (Fin.last w.length)).analyticAt _).prod hprior
      have hflow : AnalyticAt ℂ (charts a).flow (arg 0) := by
        simpa [arg] using (charts a).flow_analytic (p:=(0,prior 0)) (by simpa using hδ) (h₀ ▸ hx)
      exact hflow.comp harg


private theorem snoc_directions (q : ℕ) : (fun j : Fin (q+1) => (Pi.single j 1 : Times (q+1))) =
    Fin.snoc (fun j : Fin q => prefixInclude q (Pi.single j 1)) (Pi.single (Fin.last q) 1) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · rw [Fin.snoc_castSucc]
    funext k
    refine Fin.lastCases ?_ (fun l => ?_) k
    · simp
    · simp [Pi.single_apply]

/-- The mixed derivative once in each parameter equals the chronologically ordered
directional-derivative word. The argument uses only forward physical flows and their
integral equation at zero duration. -/
theorem mixed_derivative_lie_word {n : ℕ} {α : Type*} {Q : α → Fin n → MvPolynomial (Fin n) ℝ}
    {R δ M : ℝ} (charts : ∀ a, PulseChart (Q a) R δ M) (hδ : 0 < δ)
    {x : Fin n → ℂ} (hx : ‖x‖ < R/2) (w : List α) (f : (Fin n → ℂ) → ℂ)
    (hf : AnalyticAt ℂ f x) :
    iteratedFDeriv ℂ w.length (f ∘ wordEnd (fun a => (charts a).flow) x w) 0
      (fun j => Pi.single j 1) = lieWord Q w f x := by
  induction w generalizing f with
  | nil => simp [wordEnd,lieWord]
  | cons a w ih =>
    let v := (Pi.single (Fin.last w.length) 1 : Times (w.length+1))
    let prior := wordEnd (fun j => (charts j).flow) x w
    let full := f ∘ wordEnd (fun j => (charts j).flow) x (a::w)
    let A := fun y => fderiv ℂ f y (fieldValue (Q a) y)
    let J := prefixInclude w.length
    obtain ⟨hp0,hpa⟩ := word_zero_analytic charts hδ hx w
    obtain ⟨hw0,hwa⟩ := word_zero_analytic charts hδ hx (a::w)
    have hfull : AnalyticAt ℂ full 0 := (hw0.symm ▸ hf).comp hwa
    have hA : AnalyticAt ℂ A x := (((ContinuousLinearMap.apply ℂ ℂ : (Fin n → ℂ) →L[ℂ] ((Fin n → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ)).analyticAt_bilinear _).comp
      ((fieldValue_analytic _ _).prod hf.fderiv)
    have hline (u : Times w.length) (s : ℂ) :
        full (J u + s • v) = f ((charts a).flow (s,prior u)) := by
      change f ((charts a).flow ((J u+s • v) (Fin.last w.length),prior (fun i => (J u + s • v) i.castSucc))) = _
      congr 2
      · simp [J,v]
    have hpri : Tendsto prior (𝓝 0) (𝓝 x) := hp0 ▸ hpa.continuousAt
    have he : (fun u => fderiv ℂ full (J u) v) =ᶠ[𝓝 0] (A ∘ prior) := by
      have hj : Tendsto J (𝓝 0) (𝓝 0) := by simpa using J.continuous.tendsto 0
      filter_upwards [hj hfull.eventually_analyticAt,hpri hf.eventually_analyticAt,
        hpri (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx))] with u hu hf' hx'
      have hx'' : ‖prior u‖ < R/2 := mem_ball_zero_iff.mp hx'
      have h0 := (charts a).flow_zero hδ hx''
      have hc := (hf'.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((charts a).flow_deriv_zero hδ hx'') h0.symm)
      have hpath : HasDerivAt (fun s : ℂ => J u + s • v) v 0 := by
        simpa using (((hasDerivAt_id (0:ℂ)).smul_const v).const_add (J u))
      have h1 := hu.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (by simp)
      exact h1.unique (by simpa only [Function.comp_def,hline] using hc)
    change iteratedFDeriv ℂ (w.length+1) full 0 _ = _
    refine (congrArg (fun dirs : Fin (w.length+1) → Times (w.length+1) =>
      iteratedFDeriv ℂ (w.length+1) full 0 dirs) (snoc_directions w.length)).trans ?_
    exact (mixed_last hfull J v he (fun j => Pi.single j 1)).trans (ih A hA)


/-- The chronological word chart is analytic on an open polydisc, with explicit
radius budget given by the sum of the maximum pulse durations. -/
theorem word_analytic_bound {n : ℕ} {α : Type*} {Q : α → Fin n → MvPolynomial (Fin n) ℝ}
    {R δ M ρ : ℝ} (charts : ∀ a, PulseChart (Q a) R δ M) (hM : 0 ≤ M) (hρ : 0 < ρ)
    (hδ : ρ ≤ δ) (x : Fin n → ℂ) (w : List α) (ht : ‖x‖ + w.length * (ρ*M) < R/2) :
    let run := wordEnd (fun a => (charts a).flow) x w
    AnalyticOnNhd ℂ run (ball 0 ρ) ∧ ∀ z ∈ ball (0 : Times w.length) ρ,
      ‖run z‖ ≤ ‖x‖ + w.length*(ρ*M) := by
  induction w with
  | nil => exact ⟨fun _ _ => analyticAt_const,fun _ _ => by simp [wordEnd]⟩
  | cons a w ih =>
    have hm := mul_nonneg hρ.le hM
    have ht' : ‖x‖ + w.length*(ρ*M)<R/2 := by
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at ht; linarith
    obtain ⟨ha,hb⟩ := ih ht'
    let P : Times (w.length+1) →L[ℂ] Times w.length :=
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc
    let Y := wordEnd (fun a => (charts a).flow) x w
    have hP (z : Times (w.length+1)) (hz : z ∈ ball (0:Times (w.length+1)) ρ) :
        P z ∈ ball 0 ρ := by
      apply mem_ball_zero_iff.mpr
      apply lt_of_le_of_lt _ (mem_ball_zero_iff.mp hz)
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm z i.castSucc
    have h₁ (z : Times (w.length+1)) (hz : z ∈ ball (0:Times (w.length+1)) ρ) :
        ‖z (Fin.last w.length)‖ < ρ :=
      (norm_le_pi_norm z _).trans_lt (mem_ball_zero_iff.mp hz)
    refine ⟨fun z hz => ?_,fun z hz => ?_⟩
    · have harg := ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin (w.length+1) => ℂ) (Fin.last w.length)).analyticAt z).prod
          ((ha _ (hP z hz)).comp (P.analyticAt z))
      exact ((charts a).flow_analytic (p:=(z (Fin.last _),Y (P z))) ((h₁ _ hz).trans_le hδ)
        ((hb _ (hP z hz)).trans_lt ht')).comp (f:=fun b : Times (w.length+1) => (b (Fin.last _),Y (P b))) harg
    · have hd := (charts a).flow_displacement ((h₁ z hz).trans_le hδ) ((hb _ (hP z hz)).trans_lt ht')
      have hm' := mul_le_mul_of_nonneg_right (h₁ z hz).le hM
      change ‖(charts a).flow (z (Fin.last _),Y (P z))‖ ≤ _
      refine (norm_le_norm_sub_add _ (Y (P z))).trans ?_
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      linarith [hb _ (hP z hz)]

/-- The word of polynomial Lie derivations is recovered from explicit forward
programs, uniformly at any allowed initial point. -/
theorem lie_word_recovery {n : ℕ} {α : Type*} {Q : α → Fin n → MvPolynomial (Fin n) ℝ}
    {R δ M ρ r s B : ℝ} (charts : ∀ a, PulseChart (Q a) R δ M) (hM : 0 ≤ M)
    (hr : 0 < r) (hrρ : r < ρ) (hδ : ρ ≤ δ) (x : Fin n → ℂ)
    (w : List α) (ht : ‖x‖ + w.length*(ρ*M) < R/2)
    (f : (Fin n → ℂ) → ℂ) (hf : AnalyticOnNhd ℂ f (ball 0 (R/2)))
    (hb : ∀ y ∈ ball (0 : Fin n → ℂ) (R/2), ‖f y‖ ≤ B)
    (hB : 0 ≤ B) (hs : 0 < s) (k : ℕ) (hk : k*s < r) :
    ‖lieWord Q w f x - ∑ j ∈ Finset.range k, ∑ I : Finset (Fin w.length),
      (pulseWeight k w.length s j I : ℂ) *
        f (wordEnd (fun a => (charts a).flow) x w (ray I (((j+1:ℕ):ℂ)*s)))‖ ≤
      2^k * (((2/r)^w.length*B)*(k*s/r)^k/(1-k*s/r)) := by
  let Y := wordEnd (fun a => (charts a).flow) x w
  let W := ball (0 : Times w.length) ρ
  obtain ⟨hY,hbound⟩ := word_analytic_bound charts hM (hr.trans hrρ) hδ x w ht
  have hball (y) (hy : y ∈ W) : Y y ∈ ball 0 (R/2) := mem_ball_zero_iff.mpr ((hbound y hy).trans_lt ht)
  have hx : ‖x‖ < R/2 := by
    have hh : 0 ≤ (w.length:ℝ)*(ρ*M) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hr.trans hrρ).le hM)
    linarith
  have hF : AnalyticOnNhd ℂ (f ∘ Y) W := fun p hp => (hf _ (hball p hp)).comp (hY p hp)
  have hmaps (I : Finset (Fin w.length)) (z : ℂ) (hz : z ∈ closedBall (0:ℂ) r) : ray I z ∈ W := by
    apply mem_ball_zero_iff.mpr
    apply lt_of_le_of_lt _ hrρ
    apply (pi_norm_le_iff_of_nonneg hr.le).mpr; intro i
    change ‖z * (if i ∈ I then 1 else 0)‖ ≤ r
    split_ifs <;> simp [mem_closedBall_zero_iff.mp hz,hr.le]
  have h := mixed_forward_pulses isOpen_ball (mem_ball_self (hr.trans hrρ)) hF hmaps hr hs hB k hk
    (fun I z hz => hb _ (hball _ (hmaps _ _ (sphere_subset_closedBall hz))))
  rw [mixed_derivative_lie_word charts ((hr.trans hrρ).trans_le hδ) hx w f (hf x (mem_ball_zero_iff.mpr hx))] at h
  exact h

end PredictiveMemory.LowerPulse
