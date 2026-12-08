import PredictiveMemory.Kernel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! A finite physical-pole approximation to the slow smoothing exponential
in Lemma I.1. The retained binomial tail has unexpanded value between zero
and one. Truncation from below is what keeps every physical rate at least one. -/

noncomputable section
open Finset Set MeasureTheory Real

namespace PredictiveMemory.CubicExperiment

private def mass (m : ℕ) (x : ℝ) (i : ℕ) : ℝ :=
  (2*m).choose i * x^i * (1-x)^(2*m-i)

private theorem mass_sum (m : ℕ) (x : ℝ) :
    ∑ i ∈ range (2*m+1), mass m x i = 1 := by
  simpa [mass, mul_assoc, mul_comm, mul_left_comm, add_sub_cancel] using (add_pow x (1-x) (2*m)).symm

private def kept (m : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ (range (2*m+1)).filter (m ≤ ·), mass m x i

private def dropped (m : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ (range (2*m+1)).filter (fun i => ¬ m ≤ i), mass m x i

private theorem partitions (m : ℕ) (x : ℝ) : kept m x + dropped m x = 1 := by
  rw [kept, dropped, sum_filter_add_sum_filter_not, mass_sum]

private theorem mass_nonneg (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) (i : ℕ) :
    0 ≤ mass m x i := by
  unfold mass
  positivity [hx.1, sub_nonneg.mpr hx.2]

private theorem kept_mem (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    kept m x ∈ Set.Icc 0 1 := by
  have hp := partitions m x
  exact ⟨sum_nonneg (fun i _ => mass_nonneg m hx i),
    by linarith [show 0 ≤ dropped m x from sum_nonneg (fun i _ => mass_nonneg m hx i)]⟩

private theorem dropped_le (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) (hx' : 1-x ≤ 1/8) :
    dropped m x ≤ (1/2 : ℝ)^m := by
  have h8 : (1/8 : ℝ) ≤ 1 := by norm_num
  calc
    dropped m x ≤ ∑ i ∈ (range (2*m+1)).filter (fun i => ¬ m ≤ i),
        ((2*m).choose i : ℝ) * (1/8 : ℝ)^m := by
      apply sum_le_sum
      intro i hi
      have hj : m ≤ 2*m-i := by have := (mem_filter.mp hi).2; omega
      have hpow := (pow_le_pow_left₀ (sub_nonneg.mpr hx.2) hx' (2*m-i)).trans
        (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/8) h8 hj)
      unfold mass
      exact mul_le_mul (mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hx.1 hx.2))
        hpow (pow_nonneg (sub_nonneg.mpr hx.2) _) (Nat.cast_nonneg _)
    _ ≤ ∑ i ∈ range (2*m+1), ((2*m).choose i : ℝ) * (1/8 : ℝ)^m :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity)
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
        Nat.cast_ofNat, pow_mul, ← mul_pow]
      norm_num

/-- The positive binomial tail times the desired exponential. -/
def smoothing (a : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  exp (-a*t) * kept m (exp (-(1-a)*t/m))

theorem smoothing_bounds {a t : ℝ} (ha : a ≤ 1) (ht : 0 ≤ t) (m : ℕ) :
    smoothing a m t ∈ Set.Icc 0 (exp (-a*t)) := by
  have hx : exp (-(1-a)*t/m) ∈ Set.Icc 0 1 := ⟨(exp_pos _).le,
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr ha)) ht) (Nat.cast_nonneg _))⟩
  exact ⟨mul_nonneg (exp_pos _).le (kept_mem m hx).1,
    mul_le_of_le_one_right (exp_pos _).le (kept_mem m hx).2⟩

/-- Uniform error up to a time proportional to the truncation degree. -/
theorem smoothing_early {m : ℕ} (hm : 0 < m) {a t : ℝ} (ha : a ∈ Set.Icc 0 1)
    (ht : t ∈ Set.Icc 0 ((m : ℝ)/8)) : |exp (-a*t)-smoothing a m t| ≤ (1/2 : ℝ)^m := by
  let x := exp (-(1-a)*t/m)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hx : x ∈ Set.Icc 0 1 := ⟨(exp_pos _).le,
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr ha.2)) ht.1) hm'.le)⟩
  have hsmall : (1-x) ≤ 1/8 := by
    have he : 1 - x ≤ ((1-a)*t)/m := by
      dsimp [x]
      have h := Real.add_one_le_exp (-(1-a)*t/m)
      simp only [neg_mul, neg_div] at h ⊢
      linarith only [h]
    apply he.trans ((div_le_iff₀ hm').mpr ?_)
    nlinarith only [mul_nonneg ha.1 ht.1, ht.2]
  have hnon := (smoothing_bounds ha.2 ht.1 m).2
  rw [abs_of_nonneg (sub_nonneg.mpr hnon)]
  calc
    exp (-a*t)-smoothing a m t = exp (-a*t) * dropped m x := by
      unfold smoothing
      change _ - _ * kept m x = _
      linarith only [congrArg (exp (-a*t) * ·) (partitions m x)]
    _ ≤ (1/2 : ℝ)^m := (mul_le_of_le_one_left
      (show 0 ≤ dropped m x from sum_nonneg (fun i _ => mass_nonneg m hx i))
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.1) ht.1))).trans
        (dropped_le m hx hsmall)

/-- The index records a retained binomial term and a term in its expansion. -/
def poles (m : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  ((range (2*m+1)).filter (m ≤ ·)).sigma (fun i => range (2*m-i+1))

def smoothingRate (a : ℝ) (m : ℕ) (p : Σ _ : ℕ, ℕ) : ℝ :=
  a + (1-a)*((p.1+p.2 : ℕ) : ℝ)/m

def smoothingCoeff (m : ℕ) (p : Σ _ : ℕ, ℕ) : ℝ :=
  ((2*m).choose p.1 : ℝ) * ((2*m-p.1).choose p.2 : ℝ) * (-1)^p.2

theorem smoothingRate_mem {a : ℝ} (ha : a ∈ Set.Icc 0 1) {m : ℕ} (hm : 0 < m)
    {p} (hp : p ∈ poles m) : smoothingRate a m p ∈ Set.Icc 1 2 := by
  have h := mem_sigma.mp hp
  obtain ⟨hi, hmi⟩ := mem_filter.mp h.1
  have hs : p.1 + p.2 ≤ 2*m := by
    have := mem_range.mp hi
    have := mem_range.mp h.2
    omega
  have hlo : (m : ℝ) ≤ ((p.1+p.2 : ℕ) : ℝ) := by exact_mod_cast (hmi.trans (Nat.le_add_right ..))
  have hhi : ((p.1+p.2 : ℕ) : ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hs
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr ha.2)
  have h2 := mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr ha.2)
  constructor
  · change 1 ≤ a + _/_
    rw [← sub_le_iff_le_add', le_div_iff₀ hm']
    exact h1
  · change a + _/_ ≤ 2
    rw [← le_sub_iff_add_le', div_le_iff₀ hm']
    nlinarith only [h2, mul_nonneg ha.1 hm'.le]

/-- The exact expansion uses only normalized physical poles. -/
theorem smoothing_eq_poles (a : ℝ) (m : ℕ) (t : ℝ) :
    smoothing a m t = ∑ p ∈ poles m, smoothingCoeff m p * exp (-smoothingRate a m p * t) := by
  let x := exp (-(1-a)*t/m)
  unfold smoothing kept
  rw [Finset.mul_sum, poles, sum_sigma]
  apply sum_congr rfl
  intro i _
  change exp (-a*t) * (((2*m).choose i : ℝ) * x^i * (1-x)^(2*m-i)) = _
  have hex (j : ℕ) : exp (-a*t)*x^i*x^j = exp (-smoothingRate a m ⟨i,j⟩*t) := by
    simp only [x, ← exp_nat_mul, ← exp_add, smoothingRate, Nat.cast_add]
    congr 1
    ring
  rw [show 1-x = -x+1 by ring, add_pow]
  simp only [one_pow, mul_one]
  have hxneg (j : ℕ) : (-x)^j = (-1 : ℝ)^j * x^j := by rw [← mul_pow, neg_one_mul]
  simp_rw [hxneg]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← hex]
  simp only [smoothingCoeff]
  ring

theorem smoothingCoeff_mass (m : ℕ) :
    ∑ p ∈ poles m, |smoothingCoeff m p| ≤ (9:ℝ)^m := by
  rw [poles, sum_sigma]
  have h (i : ℕ) : (∑ j ∈ range (2*m-i+1), |smoothingCoeff m ⟨i,j⟩|) =
      ((2*m).choose i : ℝ) * 2^(2*m-i) := by
    have hcast (n : ℕ) : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg n)
    simp only [smoothingCoeff, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      mul_one, hcast]
    rw [← Finset.mul_sum, ← Nat.cast_sum, Nat.sum_range_choose]
    norm_cast
  simp_rw [h]
  apply (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun j _ _ => by positivity)).trans_eq
  calc
    _ = ((1:ℝ)+2)^(2*m) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (add_pow (1:ℝ) 2 (2*m)).symm
    _ = _ := by rw [pow_mul]; norm_num

/-- The integrability and half-line error budget include all elapsed times. -/
theorem smoothing_integral_error {m : ℕ} (hm : 0 < m) {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) :
    ∫ t in Set.Ioi (0 : ℝ), |exp (-a*t)-smoothing a m t| ≤
      ((m:ℝ)/8)*(1/2 : ℝ)^m + exp (-a*((m:ℝ)/8))/a := by
  let T : ℝ := m/8
  have hT : 0 ≤ T := by dsimp [T]; positivity
  let err := fun t => |exp (-a*t)-smoothing a m t|
  have hs : Continuous (smoothing a m) := by
    simp only [funext (smoothing_eq_poles a m)]
    fun_prop
  have he : Continuous err := by unfold err; fun_prop
  have bound (t : ℝ) (ht : 0 ≤ t) : err t ≤ exp (-a*t) := by
    unfold err
    have h := smoothing_bounds ha' ht m
    rw [abs_of_nonneg (sub_nonneg.mpr h.2)]
    linarith [h.1]
  have hint : IntegrableOn err (Set.Ioi T) := by
    apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) T).mono' he.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := T))] with t ht
    simpa [err, Real.norm_eq_abs] using bound t (hT.trans ht.le)
  rw [← intervalIntegral.integral_interval_add_Ioi' (he.intervalIntegrable (μ := volume) 0 T) hint]
  apply add_le_add
  · have h := intervalIntegral.integral_mono_on hT (he.intervalIntegrable (μ := volume) 0 T)
      (intervalIntegrable_const (c := (1/2 : ℝ)^m))
      (fun t ht => smoothing_early hm ⟨ha.le,ha'⟩ ht)
    simpa [T, intervalIntegral.integral_const, smul_eq_mul] using h
  · have h := setIntegral_mono_on hint (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) T)
      measurableSet_Ioi (fun t ht => bound t (hT.trans ht.le))
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ha)] at h
    simpa [T] using h

/-- For a target error δ, the degree bound makes the logarithmic normalization
cost explicit. The uniform time interval is 1/(4a), equal to 4 R_b H for the
smoothing rate in Appendix I. -/
theorem exists_smoothing {a δ : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ 8/a * log (8/(a*δ)) + 1 ∧
      (∀ t ∈ Set.Icc 0 (1/(4*a)), |exp (-a*t)-smoothing a m t| ≤ δ) ∧
      (∫ t in Set.Ioi (0 : ℝ), |exp (-a*t)-smoothing a m t|) ≤ δ := by
  let C := 8/(a*δ)
  let M := 8/a*log C
  let m := ⌈M⌉₊
  have had := mul_pos ha hδ
  have had' := mul_le_one₀ ha' hδ.le hδ'
  have hC : 8 ≤ C := (le_div_iff₀ had).mpr (by linarith only [had'])
  have hlog : 1 ≤ log C := by
    apply (le_log_iff_exp_le (by linarith : 0 < C)).mpr
    linarith only [exp_one_lt_three, hC]
  have hM : 0 < M := mul_pos (by positivity) (by linarith)
  have hm : 0 < m := Nat.one_le_ceil_iff.mpr hM
  have hm' : M ≤ (m : ℝ) := Nat.le_ceil _
  have hscale : log C ≤ a*((m:ℝ)/8) := by
    have h := mul_le_mul_of_nonneg_left hm' ha.le
    dsimp only [M] at h
    field_simp at h
    nlinarith only [h]
  have hwindow : 1/(4*a) ≤ (m:ℝ)/8 := by
    apply (div_le_iff₀ (by positivity : 0 < 4*a)).mpr
    nlinarith only [hlog, hscale]
  have hdec : exp (-a*((m:ℝ)/8)) ≤ a*δ/8 := by
    have h := exp_le_exp.mpr (neg_le_neg hscale)
    rw [exp_neg (log C), exp_log (by linarith : 0 < C)] at h
    simpa [C, inv_div, neg_mul] using h
  have hln : (1:ℝ)/2 ≤ log 2 := by linarith only [Real.log_two_gt_d9]
  have hbase : (1/2 : ℝ)^m = exp (-(m:ℝ)*log 2) := by
    rw [one_div, inv_pow, ← Real.exp_log (by norm_num : (0:ℝ)<2), ← exp_nat_mul,
      ← Real.exp_neg]
    simp
  have hpoint : (1/2 : ℝ)^m ≤ exp (-a*((m:ℝ)/8)) := by
    rw [hbase, exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_left hln (Nat.cast_nonneg m : (0:ℝ) ≤ m),
      mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have harea : ((m:ℝ)/8)*(1/2 : ℝ)^m ≤ exp (-a*((m:ℝ)/8)) := by
    rw [hbase]
    calc
      _ ≤ exp ((m:ℝ)/8) * exp (-(m:ℝ)*log 2) := by
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        linarith only [add_one_le_exp ((m:ℝ)/8)]
      _ ≤ _ := by
        rw [← exp_add, exp_le_exp]
        nlinarith only [mul_le_mul_of_nonneg_left hln (Nat.cast_nonneg m : (0:ℝ) ≤ m),
          mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  refine ⟨m, hm, (Nat.ceil_lt_add_one hM.le).le, ?_, ?_⟩
  · intro t ht
    exact ((smoothing_early hm ⟨ha.le,ha'⟩ ⟨ht.1,ht.2.trans hwindow⟩).trans
      (hpoint.trans hdec)).trans (by nlinarith only [mul_le_mul_of_nonneg_right ha' hδ.le, hδ])
  · apply (smoothing_integral_error hm ha ha').trans
    have htail : exp (-a*((m:ℝ)/8))/a ≤ δ/8 := (div_le_iff₀ ha).mpr (by linarith only [hdec])
    linarith only [harea.trans hdec, htail, mul_le_mul_of_nonneg_right ha' hδ.le, hδ]

theorem smoothing_continuous (a : ℝ) (m : ℕ) : Continuous (smoothing a m) := by
  simp only [funext (smoothing_eq_poles a m)]
  fun_prop

end PredictiveMemory.CubicExperiment
