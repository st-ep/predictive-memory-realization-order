import PredictiveMemory.UpperBanks

/-! Error and reset estimates on the actual continuous linear registers,
including every partial recording interval. -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped NNReal
namespace PredictiveMemory.Upper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The vector-valued integral equation on a subinterval of the clock. -/
structure OnCell (x f : ℝ → E) (a b : ℝ) : Prop where
  continuousOn : ContinuousOn x (Icc a b)
  integrable : IntervalIntegrable f volume a b
  eqn : ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, f s

omit [CompleteSpace E] in
theorem onCell_of_path {F : ℝ → E → E} {z : E} {T : ℝ≥0} {x : ℝ → E}
    (hx : MeasurableODE.Path F z T x) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    OnCell x (fun s => F s (x s)) a b := by
  have hsub : Icc a b ⊆ Icc 0 (T:ℝ) := Icc_subset_Icc ha hb
  have hi {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ T) :
      IntervalIntegrable (fun s => F s (x s)) volume l r := hx.integrable.mono_set
    (by rw [uIcc_of_le hlr,uIcc_of_le (show (0:ℝ) ≤ T from T.2)]; exact Icc_subset_Icc hl hr)
  refine ⟨hx.continuousOn.mono hsub,hi ha hab hb,?_⟩
  intro t ht
  rw [hx.eqn _ (hsub ht),hx.eqn a ⟨ha,hab.trans hb⟩,add_assoc,
    intervalIntegral.integral_add_adjacent_intervals (hi le_rfl ha (hab.trans hb)) (hi ha ht.1 (ht.2.trans hb))]

omit [CompleteSpace E] in
theorem OnCell.congr_field {x f g : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hx : OnCell x f a b)
    (he : EqOn f g (Icc a b)) : OnCell x g a b := by
  refine ⟨hx.continuousOn,hx.integrable.congr ?_,?_⟩
  · simpa [uIoc_of_le hab] using he.mono Ioc_subset_Icc_self
  · intro t ht
    rw [hx.eqn t ht,intervalIntegral.integral_congr (by simpa [uIcc_of_le ht.1] using he.mono (Icc_subset_Icc_right ht.2))]

theorem OnCell.block {J d : ℕ} (j : Fin J) {x f : ℝ → State (J*d)} {a b : ℝ}
    (hx : OnCell x f a b) :
    OnCell (fun s => stateBlock j (x s)) (fun s => stateBlock j (f s)) a b := by
  let L : State (J*d) →L[ℝ] State d := ContinuousLinearMap.pi (fun i =>
    ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (J*d) => ℝ) (finProdFinEquiv (j,i)))
  refine ⟨L.continuous.comp_continuousOn hx.continuousOn,?_,?_⟩
  · exact ⟨L.integrable_comp hx.integrable.1,L.integrable_comp hx.integrable.2⟩
  · intro t ht
    change L (x t) = L (x a) + ∫ s in a..t, L (f s)
    rw [hx.eqn t ht,map_add,L.intervalIntegral_comp_comm (hx.integrable.mono_set (by
      rw [uIcc_of_le ht.1,uIcc_of_le (ht.1.trans ht.2)]; exact Icc_subset_Icc_right ht.2))]

/-- A raw record and a softly gated record compared at any time in one cell.
Only the integrated end-strip width, the entry offset and the ideal record
norm appear in the bound. -/
theorem partial_cell {A : ℝ → E →L[ℝ] E} {χ : ℝ → ℝ} {x y : ℝ → E} {a b K R : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hA : ∀ s ∈ Icc a b, ‖A s‖ ≤ K) (hχ : ∀ s ∈ Icc a b, |χ s| ≤ 1)
    (hstrip : IntervalIntegrable (fun s => |1-χ s|) volume a b)
    (hRbound : ∀ s ∈ Icc a b, ‖y s‖ ≤ R)
    (hx : OnCell x (fun s => χ s • A s (x s)) a b)
    (hy : OnCell y (fun s => A s (y s)) a b)
    {t : ℝ} (ht : t ∈ Icc a b) :
    dist (x t) (y t) ≤
      (dist (x a) (y a) + K * (R * ∫ s in a..b, |1-χ s|)) * exp (K*(t-a)) := by
  have hfield (s : ℝ) (hs : s ∈ Icc a b) :
      ‖χ s • A s (x s) - A s (y s)‖ ≤ K*(dist (x s) (y s) + R*|1-χ s|) := by
    have he : χ s • A s (x s) - A s (y s) =
        χ s • A s (x s-y s) + (χ s-1) • A s (y s) := by
      rw [map_sub,smul_sub,sub_smul,one_smul]; abel
    rw [he,dist_eq_norm]
    apply (norm_add_le ..).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm (χ s) 1]
    have h1 := mul_le_mul (hχ s hs) (((A s).le_opNorm (x s-y s)).trans
      (mul_le_mul_of_nonneg_right (hA s hs) (norm_nonneg _))) (norm_nonneg _) zero_le_one
    have h2 := mul_le_mul_of_nonneg_left (((A s).le_opNorm (y s)).trans
      (mul_le_mul (hA s hs) (hRbound s hs) (norm_nonneg _) hK)) (abs_nonneg (1-χ s))
    linarith
  have h := Replay.trajectory_comparison (e := fun s => R*|1-χ s|) hab hK
    hx.continuousOn hy.continuousOn hx.integrable hy.integrable (hstrip.const_mul R)
    (fun s => mul_nonneg hR (abs_nonneg _)) hx.eqn hy.eqn (.of_forall hfield) t ht
  simpa only [intervalIntegral.integral_const_mul] using h

/-- A complete idle reset multiplies the entry offset by the exponential of
minus its integrated damping, independent of its entry value. -/
theorem idle_reset {x : ℝ → E} {I : E} {a b : ℝ} (hab : a ≤ b)
    (ρ : ℝ → ℝ) (hc : Continuous ρ)
    (hx : OnCell x (fun s => (-ρ s) • (x s-I)) a b) :
    x b - I = exp (-(∫ s in a..b, ρ s)) • (x a-I) := by
  let d := x a-I
  let z (t : ℝ) := exp (-(∫ s in a..t, ρ s))
  let y (t : ℝ) := I + z t • d
  have hz (t : ℝ) : HasDerivAt z ((-ρ t)*z t) t := by
    convert ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).neg.exp) using 1; simp [z,mul_comm]
  have hy (t : ℝ) : HasDerivAt y ((-ρ t) • (y t-I)) t := by
    convert ((hz t).smul_const d).const_add I using 1
    simp [y,mul_smul]
  have hyc : Continuous y := continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt
  have hfc : Continuous (fun s => (-ρ s) • (y s-I)) := hc.neg.smul (hyc.sub continuous_const)
  have hyi (s : ℝ) : y s = y a + ∫ t in a..s, (-ρ t) • (y t-I) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hy t) (hfc.intervalIntegrable a s)]
    abel
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (hc.abs.continuousOn (s:=Icc a b))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ⟨a,⟨le_rfl,hab⟩,rfl⟩)
  have hh := Replay.trajectory_comparison (e:=fun _ => 0) hab hM0 hx.continuousOn hyc.continuousOn
    hx.integrable (hfc.intervalIntegrable a b) intervalIntegrable_const (fun _ => le_rfl)
    hx.eqn (fun t _ => hyi t) (.of_forall (fun s hs => by
      rw [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_neg,dist_eq_norm,add_zero]
      exact mul_le_mul_of_nonneg_right (hM ⟨s,hs,rfl⟩) (norm_nonneg _))) b ⟨hab,le_rfl⟩
  have he : y a = x a := by simp [y,z,d]
  simp only [he,dist_self,intervalIntegral.integral_zero,mul_zero,add_zero,zero_mul] at hh
  rw [dist_le_zero.mp hh]
  simp [y,z,d]

end PredictiveMemory.Upper
