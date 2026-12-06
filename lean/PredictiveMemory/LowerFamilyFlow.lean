import PredictiveMemory.LowerFamilyEstimates
import PredictiveMemory.UpperReconstruction
import PredictiveMemory.MeasurableODE
import PredictiveMemory.Contraction
import PredictiveMemory.PredictorODE

/-! Invariance and actual controlled trajectories of the signed polynomial units. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped NNReal BigOperators
namespace PredictiveMemory.LowerFamily

theorem response_of_solves {n m : ℕ} {F : State n → Control m → State n} {u : Input m}
    {x : ℝ → State n} {T : ℝ≥0} (hx : SolvesThrough F u x T) (i : Fin n) (l : ℝ) :
    let f := fun s => F (x s) ((inputRep u).val s) i + l*x s i
    IntervalIntegrable f volume 0 T ∧ ∀ t ∈ Icc (0:ℝ) T, x t i = Bilinear.response l (x 0 i) f t := by
  let g := fun s => F (x s) ((inputRep u).val s) i
  let f := fun s => g s + l*x s i
  have hcont : ContinuousOn (fun s => x s i) (Icc (0:ℝ) T) :=
    (continuous_apply i).continuousOn.comp (Replay.solves_continuousOn hx) (mapsTo_univ _ _)
  have hg : IntervalIntegrable g volume 0 T := (intervalIntegrable_iff_integrableOn_Icc_of_le T.2).mpr
    ((hx T ⟨T.2,le_rfl⟩).1.eval i)
  have hf : IntervalIntegrable f volume 0 T := hg.add ((hcont.intervalIntegrable_of_Icc T.2).const_mul l)
  let G := fun (s v : ℝ) => -l*v + f s
  have eqg (s : ℝ) : G s (x s i) = g s := by simp [G,f]
  have hX : MeasurableODE.Path G (x 0 i) T (fun s => x s i) := by
    refine ⟨hcont, by simpa only [eqg] using hg, ?_⟩
    intro t ht; simp only [eqg]; have hxe := congrFun (hx t ht).2 i
    rwa [Pi.add_apply, eval_integral (fun j => (hx t ht).1.eval j), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ht.1] at hxe
  have rcont := (Bilinear.response_ac l (x 0 i) hf).continuousOn
  rw [uIcc_of_le (show (0:ℝ) ≤ T from T.2)] at rcont
  have hY : MeasurableODE.Path G (x 0 i) T (Bilinear.response l (x 0 i) f) := by
    refine ⟨rcont, ((rcont.intervalIntegrable_of_Icc T.2).const_mul (-l)).add hf, ?_⟩
    intro t ht; apply Bilinear.response_integral
    apply hf.mono_set; rw [uIcc_of_le ht.1, uIcc_of_le (show (0:ℝ) ≤ T from T.2)]; exact Icc_subset_Icc_right ht.2
  refine ⟨hf,hX.unique hY (K := ⟨|l|,abs_nonneg _⟩) (fun s => ?_)⟩
  apply LipschitzWith.of_dist_le_mul; intro a b; simp [G,Real.dist_eq, ← mul_sub, abs_mul]

/-- In the ball `‖z‖∞ ≤ 2` each scalar coordinate is a leaky filter with admissibly
small forcing. A first exit argument gives invariance for *every* finite-horizon solution. -/
theorem invariant_of_damped {n m : ℕ} (F : State n → Control m → State n) (l : Fin n → ℝ)
    (hF : ∀ z : State n, ‖z‖ ≤ 2 → ∀ u j, |F z u j + l j * z j| ≤ l j)
    (u : Input m) (x : ℝ → State n) (T : ℝ≥0) (hx₀ : x 0 ∈ cube n)
    (hx : SolvesThrough F u x T) : x T ∈ cube n := by
  have hxnorm : ‖x 0‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr hx₀
  let D := fun s => ‖x s‖/2
  have hD : D T ≤ 1/2 := by
    apply Replay.no_first_exit (a:=0) T.2 ((Replay.solves_continuousOn hx).norm.div_const 2)
      (by linarith) (by norm_num)
    intro t ht hs
    have hle : ‖x t‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr; intro i
      obtain ⟨hf,he⟩ := response_of_solves hx i (l i)
      rw [Real.norm_eq_abs,he t ht]; apply Bilinear.response_bound ht.1 (hx₀ i)
      · apply hf.mono_set; rw [uIcc_of_le ht.1,uIcc_of_le (show (0:ℝ) ≤ T from T.2)]; exact Icc_subset_Icc_right ht.2
      · intro s hst; rw [mul_one]; apply hF; have := hs s hst; linarith
    linarith
  intro j; exact (pi_norm_le_iff_of_nonneg zero_le_one).mp (show ‖x T‖ ≤ 1 by dsimp [D] at hD; linarith) j

/-- The global auxiliary field clips just the argument of `g`. The linear leak acts on `x`. -/
def extendedField {n k : ℕ} (ξ : Units n k) (x : State (n+1)) (u : Control 1) : State (n+1) :=
  fun i => -rate i * x i + u.val 0 * (1/8 + if i=0 then polynomial ξ (Upper.project x).val else 0)

theorem extendedField_eq {n k : ℕ} (ξ : Units n k) {x : State (n+1)} (hx : x ∈ cube _) (u : Control 1) :
    extendedField ξ x u = (law ξ).field x u := by
  ext1 i; rw [law_field]; simp [extendedField, Upper.project_fix (⟨x,hx⟩ : Control _)]

private theorem bound_drive {n k : ℕ} (hk : 0 < k) (ξ : Units n k) {z : State (n+1)}
    (hz : ∀ i, |z i| ≤ 2) (u : Control 1) (i : Fin (n+1)) :
    |u.val 0 * (1/8 + if i=0 then polynomial ξ z else 0)| ≤ rate i := by
  have he := polynomial_norm_le hk ξ (fun i => (z i : ℂ)) (fun i => by simpa using hz i)
  rw [polynomial_complex_ofReal,Complex.norm_real,Real.norm_eq_abs] at he
  rw [abs_mul]; apply (mul_le_mul (u.property 0) (abs_add_le _ _) (abs_nonneg _) (by norm_num)).trans
  rw [one_mul, abs_of_pos (by norm_num : (0:ℝ)<1/8)]; split_ifs <;> (try simp only [abs_zero, add_zero]) <;> linarith [(rate_bounds i).1]

theorem law_invariant {n k : ℕ} (hk : 0 < k) (ξ : Units n k) (u : Input 1) (x : ℝ → State (n+1)) (T : ℝ≥0)
    (hx₀ : x 0 ∈ cube _) (hx : SolvesThrough (law ξ).field u x T) : x T ∈ cube _ := by
  apply invariant_of_damped _ rate _ u x T hx₀ hx
  intro z hz v i; rw [law_field]; ring_nf
  convert bound_drive hk ξ ((pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤2)).mp hz) v i using 1; ring_nf

theorem extended_invariant {n k : ℕ} (hk : 0 < k) (ξ : Units n k) (u : Input 1) (x : ℝ → State (n+1))
    (T : ℝ≥0) (hx₀ : x 0 ∈ cube _) (hx : SolvesThrough (extendedField ξ) u x T) : x T ∈ cube _ := by
  apply invariant_of_damped _ rate _ u x T hx₀ hx
  intro z _ v i; unfold extendedField; ring_nf
  convert bound_drive hk ξ (z := (Upper.project z).val) (fun j => ((Upper.project z).property j).trans (by norm_num)) v i using 1; ring_nf

private theorem project_lip {n : ℕ} : LipschitzWith 1 (fun x : State n => (Upper.project x).val) := by
  apply LipschitzWith.of_dist_le_mul; intro x y; rw [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr; intro i
  exact (Upper.project_coord x y i).trans (norm_le_pi_norm (x-y) i)

theorem extended_continuous {n k : ℕ} (ξ : Units n k) : Continuous (fun p : State (n+1) × Control 1 => extendedField ξ p.1 p.2) := by
  have hu : Continuous (fun p : State (n+1) × Control 1 => p.2.val 0) :=
    (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)
  have hp : Continuous (polynomial ξ : State (n+1) → ℝ) := by unfold polynomial mono; fun_prop
  have hg : Continuous (fun p : State (n+1) × Control 1 => polynomial ξ (Upper.project p.1).val) :=
    hp.comp (project_lip.continuous.comp continuous_fst)
  apply continuous_pi; intro i
  have hx : Continuous (fun p : State (n+1) × Control 1 => -rate i * p.1 i) :=
    continuous_const.mul ((continuous_apply i).comp continuous_fst)
  unfold extendedField; split_ifs
  · exact hx.add (hu.mul (continuous_const.add hg))
  · exact hx.add (hu.mul continuous_const)

theorem extended_lip {n k : ℕ} (hk : 0 < k) (ξ : Units n k) (u : Control 1) :
    LipschitzWith 3 (fun x => extendedField ξ x u) := by
  apply LipschitzWith.of_dist_le_mul; intro x y
  apply (dist_pi_le_iff (by positivity)).mpr; intro i
  simp only [extendedField, dist_eq_norm]
  have h1 : |-rate i * x i - -rate i * y i| ≤ 2 * ‖x-y‖ := by
    rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg (by linarith [(rate_bounds i).1])]
    exact mul_le_mul (rate_bounds i).2 (norm_le_pi_norm (x-y) i) (abs_nonneg _) (by norm_num)
  have h2 : |u.val 0 * (1/8 + if i=0 then polynomial ξ (Upper.project x).val else 0) -
      u.val 0 * (1/8 + if i=0 then polynomial ξ (Upper.project y).val else 0)| ≤ ‖x-y‖ := by
    rw [← mul_sub, add_sub_add_left_eq_sub, abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (u.property 0)).trans
    split_ifs
    · have hp := project_lip.dist_le_mul x y
      simp only [NNReal.coe_one,one_mul,dist_eq_norm] at hp
      exact (polynomial_lipschitz hk ξ (Upper.project x).property (Upper.project y).property).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans hp)
    · simp
  rw [add_sub_add_comm]; apply (abs_add_le _ _).trans
  norm_num only [Nat.cast_ofNat, NNReal.coe_ofNat]; linarith

theorem law_paths {n k : ℕ} (hk : 0 < k) (ξ : Units n k) (z : State (n+1)) (hz : z ∈ cube _) (u : Input 1) :
    ∃ x, x 0 = z ∧ Solves (law ξ).field u x := by
  obtain ⟨x,hz',hx⟩ := MeasurableODE.exists_solves (extendedField ξ) (extended_continuous ξ) 3
    (extended_lip hk ξ) z u
  refine ⟨x,hz',fun T t ht => ?_⟩
  have he : (fun s => extendedField ξ (x s) ((inputRep u).val s)) =ᵐ[volume.restrict (Icc 0 t)]
      fun s => (law ξ).field (x s) ((inputRep u).val s) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := (0:ℝ)) (b := t))] with s hs
    exact extendedField_eq ξ (extended_invariant hk ξ u x ⟨s,hs.1⟩ (hz' ▸ hz) (hx _)) _
  exact ⟨(hx T t ht).1.congr he,(hx T t ht).2.trans (congrArg (x 0 + ·) (integral_congr_ae he))⟩

end PredictiveMemory.LowerFamily
