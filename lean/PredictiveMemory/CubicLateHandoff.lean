import PredictiveMemory.CubicTranslatedRate

/-! Uniform late-time difference of the true two-arm rates after a cut. -/
noncomputable section
open Set MeasureTheory Real Filter
open scoped NNReal
namespace PredictiveMemory.CubicExperiment.ScoreDesign
variable {k S : ℕ}

def oldConst (k : ℕ) : ℝ := 100*(crudeArm k)^2*(1/freeDecay k)^(4*k+1)
def recentConst (k : ℕ) (K X : ℝ) : ℝ := 2*(crudeArm k*10)*markedChange k K X

theorem leaf_cut_difference (D : ScoreDesign k S) (T : ℝ≥0) (a : Past 1 T) (v : Input 1) (l : Fin S)
    {K X price : ℝ} (hK : 0 ≤ K) (hX : 1 ≤ X)
    (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1) (hl : ∀ p q : ℝ, |D.bell p-D.bell q| ≤ K*|p-q|)
    (width : ∀ j ≤ k, 1/D.width j ≤ X) (vwidth : 1/D.velocityWidth ≤ X)
    (span : ∀ z, 0 ≤ z → |D.span z| ≤ exp (-z))
    (delay : ∀ z, 0 ≤ z → |D.delay z| ≤ exp (price-z)) :
    ∀ᵐ y : ℝ, 0 ≤ y → |D.leafRate (concat T a v) l (T+y)-D.leafRate v l y| ≤
      2*oldConst k*exp (price-y/4)+y^(4*k+1)*recentConst k K X*exp price*exp (-(y/2)) := by
  filter_upwards [future_mark_pair (k:=k) T a v] with y marks hy
  letI : (volume : Measure (RateTimes k)).IsAddLeftInvariant := by
    change ((volume : Measure (ArmTimes k)).prod (volume : Measure (Fin (2*k) → ℝ))).IsAddLeftInvariant
    infer_instance
  let w := concat T a v
  let o := freeOrigin k T
  let E := recentConst k K X*exp price*exp (-(y/2))
  let B := freeBox k y
  have kB : IsCompact B := isCompact_Icc.prod isCompact_Icc
  let f := fun p => D.sliceValue w l (T+y) (o+p)
  let g := D.sliceValue v l y
  let u := fun p => |D.oldSlice w l (T+y) (y/2) (o+p)|
  let z := fun p => |D.oldSlice v l y (y/2) p|
  have fi : Integrable f := (D.slice_int w l (T+y) price hB span delay).comp_add_left o
  have gi := D.slice_int v l y price hB span delay
  have ui : Integrable u := (D.oldSlice_int w l (T+y) (y/2) price hB span delay).abs.comp_add_left o
  have zi := (D.oldSlice_int v l y (y/2) price hB span delay).abs
  have ei : Integrable (B.indicator (fun _ => E)) := (integrable_indicator_iff kB.measurableSet).mpr
    (continuousOn_const.integrableOn_compact kB)
  have ep : 0 ≤ E := by unfold E recentConst markedChange gateChange crudeArm; positivity
  have point : (fun p => |f p-g p|) ≤ᵐ[volume] (fun p => u p+z p+B.indicator (fun _ => E) p) := by
    filter_upwards [marks] with p mark
    let R := atLabel p.1 0
    have transR : atLabel (o+p).1 0=(T:ℝ)+R := rfl
    have nn := Set.indicator_nonneg (s:=B) (fun _ _ => ep) p
    by_cases old : R ≤ y/2
    · have h₁ : atLabel (o+p).1 0 ≤ (T:ℝ)+y-y/2 := by rw [transR]; linarith
      have h₂ : atLabel p.1 0 ≤ y-y/2 := by change R ≤ _; linarith
      dsimp only [u,z,oldSlice]
      rw [if_pos h₁,if_pos h₂]
      apply (abs_sub _ _).trans
      exact le_add_of_nonneg_right nn
    · have hR : y/2 ≤ R := (lt_of_not_ge old).le
      have hR₀ : 0 ≤ atLabel p.1 0 := (div_nonneg hy (by norm_num : 0 ≤ (2:ℝ))).trans hR
      have toYoung : |f p-g p| ≤ B.indicator (fun _ => E) p := by
        dsimp only [f,g,sliceValue,o]
        rw [translated_join]
        by_cases mem : joinTimes k (p,y) ∈ pairEvents k
        · rw [Set.indicator_of_mem (free_supported p y mem)]
          apply D.young_pair_change T a v l _ (div_nonneg hy (by norm_num : 0 ≤ (2:ℝ))) mem hR hK hX hB hl width vwidth span delay
          intro t ht
          rw [terminal_joinTimes,join_write] at ht
          apply mark t ht
          rcases ht with h|h
          · rw [h]; exact (free_between p y mem).1.trans ((free_between p y mem).2.1 _).1
          · simpa only [Set.mem_singleton_iff.mp h] using hy
        · have hn := mt (shift_events T _ hR₀).mp mem
          rw [signedPair,Set.indicator_of_notMem hn,signedPair,Set.indicator_of_notMem mem,sub_self,abs_zero]
          exact nn
      exact toYoung.trans (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  have fw : (∫ p, f p) = D.leafRate w l (T+y) := integral_add_left_eq_self (D.sliceValue w l (T+y)) o
  rw [← fw]
  change |(∫ p, f p)-(∫ p, g p)| ≤ _
  rw [← integral_sub fi gi]
  apply abs_integral_le_integral_abs.trans ((integral_mono_ae (fi.sub gi).abs ((ui.add zi).add ei) point).trans ?_)
  change (∫ p, (u p+z p)+B.indicator (fun _ => E) p) ≤ _
  have eq₁ : (∫ p, (u p+z p)+B.indicator (fun _ => E) p) =
      (∫ p, u p+z p) + (∫ p, B.indicator (fun _ => E) p) :=
    integral_add (show Integrable (fun p => u p+z p) from ui.add zi) ei
  have eq₂ : (∫ p, u p+z p) = (∫ p, u p)+(∫ p, z p) := integral_add ui zi
  rw [eq₁,eq₂,integral_indicator kB.measurableSet,setIntegral_const,smul_eq_mul]
  have iu : (∫ p, u p) ≤ oldConst k * exp (price-y/4) := by
    dsimp only [u]
    rw [integral_add_left_eq_self (fun p => |D.oldSlice w l (T+y) (y/2) p|) o]
    convert D.old_mass w l (L:=y/2) (add_nonneg T.2 hy) hB span delay using 2 <;> ring
  have iz : (∫ p, z p) ≤ oldConst k * exp (price-y/4) := by
    convert D.old_mass v l (L:=y/2) hy hB span delay using 2 <;> ring
  change _ + volume.real (freeBox k y)*E ≤ _
  rw [freeBox_size hy]
  apply (add_le_add (add_le_add iu iz) (le_refl (y^(4*k+1)*E))).trans_eq
  dsimp only [E]; ring

/-- A fixed exponential absorbs the volume of the common recent box. -/
theorem poly_exp_bound (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    y^n * exp (-(y/2)) ≤ (4^n*n.factorial)*exp (-(y/4)) := by
  have h := (div_le_iff₀ (by positivity : (0:ℝ) < n.factorial)).mp
    (Real.pow_div_factorial_le_exp (y/4) (by positivity) n)
  have h' : y^n ≤ (4^n*n.factorial)*exp (y/4) := by
    calc _ = 4^n*(y/4)^n := by rw [← mul_pow]; congr 1; ring
         _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (4:ℝ)^n)).trans_eq (by ring)
  apply (mul_le_mul_of_nonneg_right h' (exp_pos _).le).trans_eq
  rw [mul_assoc,← exp_add]; congr 2; ring

def tailConst (k : ℕ) (K X : ℝ) : ℝ :=
  2*oldConst k+(4^(4*k+1)*((4*k+1).factorial:ℝ))*recentConst k K X

theorem late_rate (D : ScoreDesign k S) (T : ℝ≥0) (a : Past 1 T) (v : Input 1)
    {K X price : ℝ} (hK : 0 ≤ K) (hX : 1 ≤ X)
    (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1) (hl : ∀ p q : ℝ, |D.bell p-D.bell q| ≤ K*|p-q|)
    (width : ∀ j ≤ k, 1/D.width j ≤ X) (vwidth : 1/D.velocityWidth ≤ X)
    (span : ∀ z, 0 ≤ z → |D.span z| ≤ exp (-z))
    (delay : ∀ z, 0 ≤ z → |D.delay z| ≤ exp (price-z)) :
    ∀ᵐ y : ℝ, 0 ≤ y → |D.rate (concat T a v) (T+y)-D.rate v y| ≤
      S*tailConst k K X*exp (price-y/4) := by
  have allL := ae_all_iff.mpr (fun l => D.leaf_cut_difference T a v l hK hX hB hl width vwidth span delay)
  filter_upwards [allL] with y hy hy0
  rw [rate,rate,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ _l : Fin S, tailConst k K X*exp (price-y/4) := by
          apply Finset.sum_le_sum
          intro l _
          apply (hy l hy0).trans
          have nn : 0 ≤ recentConst k K X*exp price := by unfold recentConst markedChange gateChange crudeArm; positivity
          have hh := mul_le_mul_of_nonneg_right (poly_exp_bound (4*k+1) hy0) nn
          rw [sub_eq_add_neg price,exp_add]
          unfold tailConst
          linarith only [hh]
       _ = _ := by simp; ring

end PredictiveMemory.CubicExperiment.ScoreDesign
