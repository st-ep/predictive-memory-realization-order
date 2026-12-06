import PredictiveMemory.EndpointEstimates
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Semicontinuity.Basic

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology NNReal
namespace PredictiveMemory.Replay

private theorem cube_eq_closedBall (m : ℕ) : cube m = closedBall 0 1 := by
  ext x
  simp [cube, mem_closedBall, pi_norm_le_iff_of_nonneg zero_le_one, Real.norm_eq_abs]

private theorem control_dist_le {m : ℕ} (x y : Control m) : dist x y ≤ 2 := by
  have hx : ‖x.val‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => by simpa [Real.norm_eq_abs] using x.property i)
  have hy : ‖y.val‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => by simpa [Real.norm_eq_abs] using y.property i)
  change dist x.val y.val ≤ 2
  calc dist x.val y.val ≤ dist x.val 0 + dist 0 y.val := dist_triangle _ _ _
       _ ≤ 2 := by rw [dist_zero_right, dist_zero_left]; linarith

theorem control_dist_integrable {m : ℕ} (u v : RawInput m) (a b : ℝ) :
    IntervalIntegrable (fun s => dist (u.val s) (v.val s)) volume a b := by
  apply (intervalIntegrable_const (c := (2:ℝ))).mono_fun'
  · exact (u.property.dist v.property).aestronglyMeasurable
  · exact .of_forall fun t => by simpa [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using control_dist_le (u.val t) (v.val t)

/-- Use a given measurable representative in the integral equation. -/
theorem raw_solution {r m : ℕ} (Z : Predictor r m) (u : RawInput m)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    let x := Z.trajectory (inputOf u)
    let f := fun s => Z.field (x s) (u.val s)
    IntervalIntegrable f volume a b ∧ ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, f s := by
  dsimp only
  let x := Z.trajectory (inputOf u)
  let f := fun s => Z.field (x s) (u.val s)
  let f' := fun s => Z.field (x s) ((inputRep (inputOf u)).val s)
  have hrep : (inputRep (inputOf u)).val =ᵐ[volume.restrict (Ici 0)] u.val :=
    Quotient.exact (Quotient.out_eq (inputOf u))
  have heq : f' =ᵐ[volume.restrict (Ici 0)] f := hrep.mono fun s e => by simp [f',f,e]
  have eq_t (t : ℝ) (ht : 0 ≤ t) : IntervalIntegrable f volume 0 t ∧ x t = x 0 + ∫ s in (0:ℝ)..t, f s := by
    have hs := (Z.solves (inputOf u) ⟨t,ht⟩ t ⟨ht,le_rfl⟩)
    have e := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Ici_self (a := (0:ℝ)) (b:=t)) heq
    refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le ht).2 ((integrable_congr e).mp hs.1), ?_⟩
    rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
    exact hs.2.trans (congrArg (x 0 + ·) (integral_congr_ae e))
  have hb := ha.trans hab
  have hint := (eq_t b hb).1
  have subint (t : ℝ) (ht : t ∈ Icc a b) : IntervalIntegrable f volume a t := by
    apply hint.mono_set
    rw [uIcc_of_le ht.1, uIcc_of_le hb]
    exact Icc_subset_Icc ha ht.2
  refine ⟨subint b ⟨hab,le_rfl⟩, ?_⟩
  intro t ht
  change x t = x a + ∫ s in a..t, f s
  rw [(eq_t _ (ha.trans ht.1)).2, (eq_t a ha).2, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals (eq_t a ha).1 (subint t ht)]

/-- A uniform Lipschitz constant on each compact state ball, simultaneously
for every admissible control, follows from joint local Lipschitz regularity. -/
theorem uniform_ball {r m : ℕ} (Z : Predictor r m) (M : ℝ) :
    ∃ K : ℝ≥0, ∀ x y : State r, ‖x‖ ≤ M → ‖y‖ ≤ M → ∀ u v : Control m,
      ‖Z.field x u-Z.field y v‖ ≤ K * (dist x y + dist u v) := by
  letI : CompactSpace (Control m) := isCompact_iff_compactSpace.mp
    (show IsCompact (cube m) by rw [cube_eq_closedBall]; exact isCompact_closedBall _ _)
  have hS := (isCompact_closedBall (0:State r) M).prod (isCompact_univ (X := Control m))
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS Z.regular.locallyLipschitzOn
  refine ⟨K, fun x y hx hy u v => ?_⟩
  have hxy := hK.dist_le_mul (x,u) ⟨by simpa using hx, Set.mem_univ _⟩ (y,v) ⟨by simpa using hy, Set.mem_univ _⟩
  rw [dist_eq_norm] at hxy
  refine hxy.trans ?_
  apply mul_le_mul_of_nonneg_left _ K.2
  rw [Prod.dist_eq]
  exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)

/-- A common control continuation preserves equality at a fixed deterministic cut. -/
theorem common_future_eq {r m : ℕ} (Z : Predictor r m) (u v : RawInput m)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hinit : Z.trajectory (inputOf u) a = Z.trajectory (inputOf v) a)
    (hc : ∀ᵐ t : ℝ, t ∈ Icc a b → u.val t = v.val t) :
    Z.trajectory (inputOf u) b = Z.trajectory (inputOf v) b := by
  let x := Z.trajectory (inputOf u); let y := Z.trajectory (inputOf v)
  have hsub := Icc_subset_Icc_left (b := b) ha
  have hxc : ContinuousOn x (Icc a b) := (solves_continuousOn (Z.solves _ ⟨b,ha.trans hab⟩)).mono hsub
  have hyc : ContinuousOn y (Icc a b) := (solves_continuousOn (Z.solves _ ⟨b,ha.trans hab⟩)).mono hsub
  obtain ⟨Mx,hMx⟩ := isCompact_Icc.bddAbove_image hxc.norm
  obtain ⟨My,hMy⟩ := isCompact_Icc.bddAbove_image hyc.norm
  obtain ⟨K,hK⟩ := uniform_ball Z (max Mx My)
  obtain ⟨hxI,hx⟩ := raw_solution Z u ha hab
  obtain ⟨hyI,hy⟩ := raw_solution Z v ha hab
  have hg := trajectory_comparison (x:=x) (y:=y) (e:=fun _ => 0) hab K.2 hxc hyc hxI hyI intervalIntegrable_const
      (fun _ => le_rfl) hx hy (hc.mono (by
        intro s hs hst
        have e := hs hst
        have := hK (x s) (y s) ((hMx ⟨s,hst,rfl⟩).trans (le_max_left _ _))
          ((hMy ⟨s,hst,rfl⟩).trans (le_max_right _ _)) (u.val s) (v.val s)
        simpa [e] using this)) b ⟨hab,le_rfl⟩
  exact dist_le_zero.mp (by simpa [x,y,hinit] using hg)

/-- A bound proved up to the first exit at distance one extends to the whole interval. -/
theorem no_first_exit {D : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn D (Icc a b)) (h0 : D a < 1) (hB : B < 1)
    (estimate : ∀ t ∈ Icc a b, (∀ s ∈ Icc a t, D s ≤ 1) → D t ≤ B) : D b ≤ B := by
  by_cases h : (Icc a b ∩ D ⁻¹' Ici 1).Nonempty
  · obtain ⟨t,ht,hle⟩ := (hc.upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc 1).exists_isLeast h
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc ht.1.1
      (hc.mono (Icc_subset_Icc_right ht.1.2)) (show (1:ℝ) ∈ Icc (D a) (D t) from ⟨h0.le, ht.2⟩)
    have hut : u = t := le_antisymm hu.2 (hle ⟨⟨hu.1,hu.2.trans ht.1.2⟩, he.ge⟩)
    subst u
    have hsmall := estimate t ht.1 (fun s hs => by
      rcases hs.2.lt_or_eq with hst | rfl
      · by_contra! hgt
        exact hst.not_ge (hle ⟨⟨hs.1, hs.2.trans ht.1.2⟩, hgt.le⟩)
      · exact he.le)
    linarith
  · apply estimate b ⟨hab,le_rfl⟩
    intro s hs
    by_contra! hgt
    exact h ⟨s, hs, hgt.le⟩

/-- For a fixed horizon and reference input, the endpoint has a uniform local
L¹ modulus. The comparison tube and constant are chosen before the perturbation. -/
theorem local_endpoint_stability {r m : ℕ} (Z : Predictor r m) (u : RawInput m) (T : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : RawInput m,
      let e := ∫ t in (0:ℝ)..T, dist (u.val t) (v.val t)
      C*e < 1 → dist (Z.trajectory (inputOf u) T) (Z.trajectory (inputOf v) T) ≤ C*e := by
  let x := Z.trajectory (inputOf u)
  have hxc : ContinuousOn x (Icc 0 T) := solves_continuousOn (Z.solves _ T)
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hxc.norm
  obtain ⟨K,hK⟩ := uniform_ball Z (M+1)
  let C := ((K:ℝ)+1)*Real.exp (K*T)
  have hC : 0 < C := mul_pos (by positivity) (Real.exp_pos _)
  refine ⟨C,hC,?_⟩
  intro v
  let y := Z.trajectory (inputOf v)
  let e := fun t => dist (u.val t) (v.val t)
  let A := ∫ t in (0:ℝ)..T, e t
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg_of_forall T.2 (fun _ => dist_nonneg)
  have hyc : ContinuousOn y (Icc 0 T) := solves_continuousOn (Z.solves _ T)
  have hinit : x 0 = y 0 := (Z.initial _).trans (Z.initial _).symm
  change C*A < 1 → dist (x T) (y T) ≤ C*A
  intro hsmall
  apply no_first_exit (D := fun t => dist (x t) (y t)) T.2
    (by simpa [dist_eq_norm] using (hxc.sub hyc).norm) (by simp [hinit]) hsmall
  intro t ht hin
  have hsub := Icc_subset_Icc_right (a:=(0:ℝ)) ht.2
  obtain ⟨hxI,hx⟩ := raw_solution Z u le_rfl ht.1
  obtain ⟨hyI,hy⟩ := raw_solution Z v le_rfl ht.1
  have htube (s : ℝ) (hs : s ∈ Icc 0 t) : ‖x s‖ ≤ M + 1 ∧ ‖y s‖ ≤ M+1 := by
    have hxM : ‖x s‖ ≤ M := hM ⟨s,hsub hs,rfl⟩
    have hdist := hin s hs
    have htri := dist_triangle (y s) (x s) 0
    rw [dist_zero_right,dist_zero_right,dist_comm (y s) (x s)] at htri
    constructor <;> linarith
  have hcomp := trajectory_comparison (x:=x) (y:=y) (e:=e) ht.1 K.2 (hxc.mono hsub) (hyc.mono hsub)
    hxI hyI (control_dist_integrable u v _ _) (fun _ => dist_nonneg) hx hy
    (.of_forall (fun s hs => hK _ _ (htube s hs).1 (htube s hs).2 _ _)) t ⟨ht.1,le_rfl⟩
  rw [hinit,dist_self,zero_add,sub_zero] at hcomp
  have hleA : (∫ s in (0:ℝ)..t, e s) ≤ A := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (.of_forall fun _ => dist_nonneg) (control_dist_integrable u v _ _)
  have hExp : Real.exp (K*t) ≤ Real.exp (K*T) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.2)
  calc dist (x t) (y t) ≤ _ := hcomp
       _ ≤ K*A*Real.exp (K*T) := mul_le_mul (mul_le_mul_of_nonneg_left hleA K.2) hExp
          (Real.exp_pos _).le (mul_nonneg K.2 hA)
       _ ≤ C*A := by dsimp [C]; nlinarith [mul_nonneg (Real.exp_pos ((K:ℝ)*T)).le hA]

end PredictiveMemory.Replay
