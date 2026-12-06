import PredictiveMemory.UpperWords
import PredictiveMemory.Contraction
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The chain rule for chronological fields along an actual measurable-input trajectory. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal Topology
namespace PredictiveMemory.Upper

def channel {m : ℕ} (u : Control m) (j : Fin (m+1)) : ℝ :=
  Fin.cases 1 (fun k => u.val k) j

theorem channel_bound {m : ℕ} (u : Control m) (j : Fin (m+1)) : |channel u j| ≤ 1 := by
  cases j using Fin.cases with
  | zero => norm_num [channel]
  | succ k => exact u.property k

theorem channel_measurable {m : ℕ} (u : Input m) (j : Fin (m+1)) :
    Measurable (fun t => channel ((inputRep u).val t) j) := by
  cases j using Fin.cases with
  | zero => exact measurable_const
  | succ k => exact (measurable_pi_apply k).comp (measurable_subtype_coe.comp (inputRep u).property)

theorem channel_mul_integrable {m : ℕ} (u : Input m) (j : Fin (m+1))
    {f : ℝ → ℝ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => channel ((inputRep u).val t) j * f t) volume a b := by
  constructor <;> apply Integrable.bdd_mul (c:=1) (by first | exact hf.1 | exact hf.2)
    (channel_measurable u j).aestronglyMeasurable
    (Eventually.of_forall fun t => channel_bound _ _)

theorem field_norm {n m : ℕ} (U : NormalizedUnit n m) {x : State n} (hx : x∈cube n)
    (u : Control m) : ‖U.toUnitLaw.field x u‖ ≤ 20*(m+1:ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  change |U.drift x b + ∑ j, u.val j * U.actuator j x b| ≤ _
  calc
    _ ≤ |U.drift x b| + ∑ j, |u.val j * U.actuator j x b| :=
      (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ 20 + ∑ _j : Fin m, (1:ℝ)*20 := by
      apply add_le_add (normalized_bound (U.drift_holo b) hx)
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (u.property j) (normalized_bound (U.actuator_holo j b) hx)
        (abs_nonneg _) zero_le_one
    _ = _ := by simp; ring

theorem path_lipschitz {n m : ℕ} (U : NormalizedUnit n m) {u : Input m}
    {x : ℝ → State n} {T : ℝ≥0} (h : SolvesThrough U.toUnitLaw.field u x T)
    (hc : ∀t∈Icc (0:ℝ) T, x t∈cube n) :
    LipschitzOnWith (20*(m+1:ℝ≥0)) x (Icc (0:ℝ) T) := by
  let f := fun t => U.toUnitLaw.field (x t) ((inputRep u).val t)
  have hI : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le T.2).mpr (h T ⟨T.2,le_rfl⟩).1
  have primitive (t : ℝ) (ht : t∈Icc (0:ℝ) T) : x t = x 0 + ∫s in (0:ℝ)..t, f s := by
    simpa [intervalIntegral.integral_of_le ht.1, integral_Icc_eq_integral_Ioc, f] using (h t ht).2
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht s hs
  have d (a b : ℝ) (ha : a∈Icc (0:ℝ) T) (hb : b∈Icc (0:ℝ) T) : uIcc a b ⊆ Icc (0:ℝ) T :=
    uIcc_subset_Icc ha hb
  have eq : x t - x s = ∫r in s..t, f r := by
    have hst := intervalIntegral.integral_add_adjacent_intervals (a:=0) (b:=s) (c:=t)
      (hI.mono_set (by rw [uIcc_of_le T.coe_nonneg]; exact d 0 s ⟨le_rfl,T.2⟩ hs))
      (hI.mono_set (by rw [uIcc_of_le T.coe_nonneg]; exact d s t hs ht))
    rw [primitive _ ht, primitive _ hs, ←hst]
    abel
  rw [dist_eq_norm, eq, Real.dist_eq]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    fun r hr => field_norm U (hc r (d s t hs ht (uIoc_subset_uIcc hr))) _

theorem path_ae_deriv {n m : ℕ} (U : NormalizedUnit n m) {u : Input m}
    {x : ℝ → State n} {T : ℝ≥0} (h : SolvesThrough U.toUnitLaw.field u x T) :
    ∀ᵐ t : ℝ, t ∈ Icc (0:ℝ) T → HasDerivAt (fun s => complexify (x s))
      (complexify (U.toUnitLaw.field (x t) ((inputRep u).val t))) t := by
  choose v _ he hd using Bilinear.coordinate_primitive h
  filter_upwards [ae_all_iff.mpr hd, (volume : Measure ℝ).ae_ne 0,
    (volume : Measure ℝ).ae_ne (T:ℝ)] with t ht h0 hT hmem
  have hm : Ioo (0:ℝ) T ∈ 𝓝 t := Ioo_mem_nhds (lt_of_le_of_ne hmem.1 h0.symm)
    (lt_of_le_of_ne hmem.2 hT)
  apply hasDerivAt_pi.mpr
  intro i
  apply Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt
  apply (ht i hmem).congr_of_eventuallyEq
  filter_upwards [hm] with s hs
  exact (he i s ⟨hs.1.le,hs.2.le⟩).symm

theorem field_decompose {n m : ℕ} (U : NormalizedUnit n m) {x : State n}
    (hx : x∈cube n) (u : Control m) :
    complexify (U.toUnitLaw.field x u) =
      ∑ j : Fin (m+1), (channel u j : ℂ) •
        ∑ b, complexComponent U j b (complexify x) • basis b := by
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basis, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [(complexComponent_spec U _ _).2.2 x hx]
  rw [Fin.sum_univ_succ]
  simp [channel, realComponent, complexify, UnitLaw.field]

theorem deriv_field {n m : ℕ} (U : NormalizedUnit n m) {x : State n}
    (hx : x∈cube n) (u : Control m) (g : CState n → ℂ) :
    (fderiv ℂ g (complexify x) (complexify (U.toUnitLaw.field x u))).re =
      ∑ j, channel u j * (derivAlong U j g (complexify x)).re := by
  rw [field_decompose U hx]
  simp [map_sum, map_smul, derivAlong, Complex.re_sum]

def wordValue {n m : ℕ} (U : NormalizedUnit n m) (w : List (Fin (m+1)))
    (b : Fin n) (x : State n) : ℝ := (wordOp U w (fun z => z b) (complexify x)).re

theorem word_lipschitz {n m : ℕ} (U : NormalizedUnit n m) (w : List (Fin (m+1))) (b : Fin n) :
    ∃ K : ℝ≥0, LipschitzOnWith K (wordValue U w b) (cube n) := by
  obtain ⟨_,hg,hb⟩ := coordinate_word_regular U w b
  exact restriction_lipschitz (by norm_num) hg hb

/-- Fundamental chronological identity, with the input evaluated at a measurable
representative and each differential word evaluated on the physical trajectory. -/
theorem word_integral {n m : ℕ} (U : NormalizedUnit n m) (w : List (Fin (m+1))) (b : Fin n)
    {u : Input m} {x : ℝ → State n} {T : ℝ≥0}
    (h : SolvesThrough U.toUnitLaw.field u x T) (hc : ∀ t∈Icc (0:ℝ) T, x t∈cube n) :
    wordValue U w b (x T) = wordValue U w b (x 0) +
      ∑ j, ∫s in (0:ℝ)..T, channel ((inputRep u).val s) j * wordValue U (j::w) b (x s) := by
  let g := wordOp U w (fun z => z b)
  let G := fun s => wordValue U w b (x s)
  let f := fun j s => channel ((inputRep u).val s) j * wordValue U (j::w) b (x s)
  obtain ⟨_,hg,_⟩ := coordinate_word_regular U w b
  have pathLip := path_lipschitz U h hc
  have lips (v : List (Fin (m+1))) : ∃ K : ℝ≥0,
      LipschitzOnWith K (fun t => wordValue U v b (x t)) (uIcc (0:ℝ) T) := by
    obtain ⟨K,hK⟩ := word_lipschitz U v b
    rw [uIcc_of_le T.coe_nonneg]
    exact ⟨_,hK.comp pathLip hc⟩
  have hI (j : Fin (m+1)) : IntervalIntegrable (f j) volume 0 T :=
    channel_mul_integrable u j ((lips (j::w)).choose_spec.continuousOn.intervalIntegrable)
  have hd : ∀ᵐ t : ℝ, t ∈ Icc (0:ℝ) T → HasDerivAt G (∑j, f j t) t := by
    filter_upwards [path_ae_deriv U h] with t ht hmem
    have hz : complexify (x t) ∈ complexTube n (1/8) :=
      mem_iUnion.mpr ⟨⟨x t,hc t hmem⟩, mem_ball_self (by norm_num)⟩
    have hdg : HasFDerivAt g (fderiv ℂ g (complexify (x t))) (complexify (x t)) :=
      (hg.differentiableAt ((complexTube_open _ _).mem_nhds hz)).hasFDerivAt
    have derivG := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      ((hdg.restrictScalars ℝ).comp_hasDerivAt t (ht hmem))
    exact (deriv_field U (hc t hmem) ((inputRep u).val t) g) ▸ derivG
  have ac := (lips w).choose_spec.absolutelyContinuousOnInterval
  have hFTC := ac.integral_deriv_eq_sub
  have he : (∫ t in (0:ℝ)..T, deriv G t) = ∫ t in (0:ℝ)..T, ∑j, f j t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hd] with t ht hmem
    exact (ht (by simpa [uIcc_of_le T.coe_nonneg] using uIoc_subset_uIcc hmem)).deriv
  rw [intervalIntegral.integral_finset_sum (fun j _ => hI j)] at he
  exact eq_add_of_sub_eq' (hFTC.symm.trans he)

end PredictiveMemory.Upper
