import PredictiveMemory.CubicLateHandoff
import PredictiveMemory.CubicRateHandoff
import PredictiveMemory.BExperimentSmoothing

/-! Scalar restart of the actual smoothed score. The absolute mass in a
short window and the exponentially decaying late rate enter separately. -/
noncomputable section
open Set MeasureTheory Real Filter
open scoped NNReal ENNReal
namespace PredictiveMemory.CubicExperiment

theorem smoothing_weighted_error {a : ℝ} {m : ℕ} (hm : 0 < m) (ha : a ∈ Icc (0:ℝ) 1)
    {z : ℝ} (hz : 0 ≤ z) :
    |smoothing a m z-exp (-a*z)| ≤ exp (-a*(m:ℝ)/16)*exp (-(a/2)*z) := by
  rw [abs_sub_comm,← exp_add]
  by_cases early : z ≤ (m:ℝ)/8
  · apply (smoothing_early hm ha ⟨hz,early⟩).trans
    have base : (1/2:ℝ)^m=exp (-(m:ℝ)*log 2) := by
      rw [one_div,inv_pow,← Real.exp_log (by norm_num : 0 < (2:ℝ)),← exp_nat_mul,← exp_neg]; simp
    rw [base,exp_le_exp]
    have az := mul_le_mul_of_nonneg_left early ha.1
    have half : (1:ℝ)/2 ≤ log 2 := by linarith only [log_two_gt_d9]
    nlinarith only [az,mul_le_mul_of_nonneg_left half (Nat.cast_nonneg m : 0 ≤ (m:ℝ)),
      mul_le_mul_of_nonneg_right ha.2 (Nat.cast_nonneg m : 0 ≤ (m:ℝ)),(Nat.cast_nonneg m : 0 ≤ (m:ℝ))]
  · obtain ⟨h0,h1⟩ := smoothing_bounds ha.2 hz m
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    apply (sub_le_self _ h0).trans (exp_le_exp.mpr ?_)
    nlinarith only [mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge early)) ha.1]

namespace ScoreDesign
variable {k S : ℕ}

theorem score_smoothing_error (D : ScoreDesign k S) {a τ M : ℝ} {m : ℕ} (ha : 0 < a) (ha' : a ≤ 1)
    (hτ : 0 < τ) (hM : 0 ≤ M) (hm : 0 < m) (smooth : D.smoothing = CubicExperiment.smoothing a m)
    (hwin : ∀ u (l : Fin S) (q : ℝ),
      (∫⁻ x in (fun x : Times k => atLabel x.2 (2*k)) ⁻¹' Icc (q-τ) q,D.pairDensity u l x) ≤ ENNReal.ofReal M)
    (u : Input 1) (t : ℝ≥0) :
    |D.score u t-Bilinear.response a 0 (D.rate u) t| ≤
      exp (-a*(m:ℝ)/16) * ((S*M)/(1-exp (-(a/2)*τ))) := by
  let r := D.rate u
  let E := exp (-a*(m:ℝ)/16)
  have ri := D.rate_intervalIntegrable u
  have cs := D.smoothing_cont
  have s : IntervalIntegrable (fun x : ℝ => D.smoothing (t-x)*r x) volume 0 t :=
    (ri 0 t).continuousOn_mul (g := fun x : ℝ => D.smoothing (t-x)) (by fun_prop)
  have e : IntervalIntegrable (fun x : ℝ => exp (-a*(t-x))*r x) volume 0 t :=
    (ri 0 t).continuousOn_mul (g := fun x : ℝ => exp (-a*(t-x))) (by fun_prop)
  have g : IntervalIntegrable (fun x : ℝ => exp (-(a/2)*(t-x))*|r x|) volume 0 t :=
    (ri 0 t).abs.continuousOn_mul (g := fun x : ℝ => exp (-(a/2)*(t-x))) (by fun_prop)
  rw [D.score_eq_smoothed_rate,Bilinear.response_duhamel,mul_zero,zero_add,← intervalIntegral.integral_sub s e]
  apply (intervalIntegral.abs_integral_le_integral_abs t.2).trans
  calc _ ≤ ∫ x in (0:ℝ)..t, E*(exp (-(a/2)*(t-x))*|r x|) := by
          apply intervalIntegral.integral_mono_on t.2 (s.sub e).abs (g.const_mul E)
          intro x hx
          rw [← sub_mul,abs_mul,smooth,← mul_assoc]
          exact mul_le_mul_of_nonneg_right (smoothing_weighted_error hm ⟨ha.le,ha'⟩ (sub_nonneg.mpr hx.2)) (abs_nonneg _)
       _ ≤ _ := by
         rw [intervalIntegral.integral_const_mul]
         apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
         apply discounted_window_mass_of_int (fun b c => (ri b c).abs) (fun x => abs_nonneg _) hτ (by positivity) (by positivity) _ t.2
         intro b c _ h h'
         exact D.rate_window u hM h h' (hwin u)

theorem late_integral_bound (f : ℝ → ℝ) (hi : ∀ a b, IntervalIntegrable f volume a b)
    {A price H t : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H)
    (h : ∀ᵐ y : ℝ, 0 ≤ y → |f y| ≤ A*exp (price-y/4)) :
    (∫ y in min t H..t, |f y|) ≤ 4*A*exp (price-H/4) := by
  by_cases short : t ≤ H
  · rw [min_eq_left short,intervalIntegral.integral_same]; positivity
  rw [min_eq_right (le_of_lt (lt_of_not_ge short))]
  have ht := (lt_of_not_ge short).le
  let b : ℝ := -(1/4)
  have hb : b < 0 := by norm_num [b]
  have hh := integrableOn_exp_mul_Ioi hb H
  have bound := setIntegral_mono_set (s := Ioc H t) hh (ae_of_all _ (fun y => (exp_pos _).le))
    (ae_of_all _ (fun y (hy : y ∈ Ioc H t) => hy.1))
  rw [integral_exp_mul_Ioi hb] at bound
  calc _ ≤ ∫ y in H..t, (A*exp price)*exp (b*y) := by
          apply intervalIntegral.integral_mono_ae_restrict ht (hi H t).abs (by apply Continuous.intervalIntegrable; fun_prop)
          apply (ae_restrict_iff' measurableSet_Icc).mpr
          filter_upwards [h] with y hy mem
          apply (hy (hH.trans mem.1)).trans_eq
          rw [mul_assoc A,← exp_add]; congr 2; dsimp [b]; ring
       _ = (A*exp price)*(∫ y in Ioc H t, exp (b*y)) := by rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le ht]
       _ ≤ _ := by
         apply (mul_le_mul_of_nonneg_left bound (mul_nonneg hA (exp_pos _).le)).trans_eq
         rw [sub_eq_add_neg price,exp_add]; dsimp [b]; ring_nf

/-- The same restart coefficient works for arbitrary input and arbitrary cut.
The three smoothing residuals occur at the cut, rest, and observation. -/
theorem score_cut (D : ScoreDesign k S) {a H early late err : ℝ} (ha : 0 ≤ a)
    (hs : ∀ u (t : ℝ≥0), |D.score u t-Bilinear.response a 0 (D.rate u) t| ≤ err)
    (he : ∀ T x v (t : ℝ≥0), (∫ y in (0:ℝ)..min (t:ℝ) H,
      |D.rate (concat T x v) (T+y)-D.rate v y|) ≤ early)
    (hl : ∀ T x v (t : ℝ≥0), (∫ y in min (t:ℝ) H..t,
      |D.rate (concat T x v) (T+y)-D.rate v y|) ≤ late)
    (T : ℝ≥0) (x : Past 1 T) (v : Input 1) (t : ℝ≥0) :
    |exp (-a*t)*D.score (concat T x v) T+D.score v t-D.score (concat T x v) (T+t)| ≤
      3*err+early+late := by
  let w := concat T x v
  let f := fun y : ℝ => D.rate w (T+y)
  let A := exp (-a*t)
  have ann : 0 ≤ A := (exp_pos _).le
  have a1 : A ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) t.2)
  have fi (l r : ℝ) : IntervalIntegrable f volume l r := by
    simpa [f,add_comm (T:ℝ)] using (D.rate_intervalIntegrable w (l+T) (r+T)).comp_add_right T
  have vi := D.rate_intervalIntegrable v
  have eqr : Bilinear.response a 0 (D.rate w) (T+t) =
      A*Bilinear.response a 0 (D.rate w) T+Bilinear.response a 0 f t := by
    rw [Bilinear.response_restart a 0 (T:ℝ) t (D.rate w) (D.rate_intervalIntegrable w),
      Bilinear.response_duhamel a (Bilinear.response ..),Bilinear.response_duhamel a 0 f,mul_zero,zero_add]
  have cut : |A*(D.score w T-Bilinear.response a 0 (D.rate w) T)| ≤ err := by
    rw [abs_mul,abs_of_nonneg ann]; exact (mul_le_of_le_one_left (abs_nonneg _) a1).trans (hs w T)
  have rest := hs v t
  have obs := hs w (T+t)
  rw [NNReal.coe_add,eqr] at obs
  have hd := response_difference ha t.2 f (D.rate v) (fi 0 t) (vi 0 t)
  have split := intervalIntegral.integral_add_adjacent_intervals
    ((fi 0 (min (t:ℝ) H)).sub (vi 0 _)).abs ((fi (min (t:ℝ) H) t).sub (vi _ t)).abs
  have gap := hd.trans (split.ge.trans (add_le_add (he T x v t) (hl T x v t)))
  change |A*D.score w T+D.score v t-D.score w (T+t)| ≤ _
  have inequality {a₁ a₂ b₁ b₂ y z c d : ℝ}
      (ca : |a₁-a₂| ≤ err) (cb : |b₁-b₂| ≤ err) (co : |y-(a₂+c)| ≤ err)
      (cg : |c-b₂| ≤ early+late) (hy : z=a₁+b₁-y) : |z| ≤ 3*err+early+late := by
    rw [abs_le] at ca cb co cg ⊢
    constructor <;> linarith only [ca.1,ca.2,cb.1,cb.2,co.1,co.2,cg.1,cg.2,hy]
  rw [mul_sub] at cut
  exact inequality (d:=0) cut rest obs gap rfl

end ScoreDesign
end PredictiveMemory.CubicExperiment
