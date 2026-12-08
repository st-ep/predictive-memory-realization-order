import PredictiveMemory.BUpperAnalyticIntegral
import PredictiveMemory.BPhysicalCoefficientSampling
import PredictiveMemory.BPhysicalAddress

/-! Analytic sampling of the common return-filter rate in Appendix H.
The response bound is uniform in the age of the history. -/

noncomputable section
open Real Set MeasureTheory Metric
namespace PredictiveMemory.BPhysical.FilterSampling

def rate (z : ℂ) : ℂ := (3/2) * ((1+z)/(1-z))

def realRate (z : ℝ) : ℝ := (3/2) * ((1+z)/(1-z))

theorem rate_real (x : ℝ) : rate x = (realRate x:ℂ) := by
  simp [rate,realRate]

theorem rate_mem {x : ℝ} (hx : |x| ≤ 1/7) : realRate x ∈ Icc 1 2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hpos : 0 < 1-x := by linarith
  rw [realRate,mul_div_assoc']
  exact ⟨(le_div_iff₀ hpos).mpr (by linarith),(div_le_iff₀ hpos).mpr (by linarith)⟩

def target (L : ℝ) : ℝ := (L-3/2)/(L+3/2)

theorem target_abs {L : ℝ} (hL : 0 < L) : |target L| < 1 := by
  rw [target,abs_div,abs_of_pos (by positivity : 0 < L+3/2),div_lt_one (by positivity),abs_lt]
  constructor <;> linarith

theorem rate_target {L : ℝ} (hL : 0 < L) : realRate (target L) = L := by
  unfold realRate target
  field_simp
  ring

private theorem nonzero_denom {z : ℂ} (hz : ‖z‖ < 1) : 1-z ≠ 0 := by
  intro he
  rw [← sub_eq_zero.mp he,norm_one] at hz
  exact lt_irrefl _ hz

theorem rate_re {z : ℂ} (hz : ‖z‖ < 1) :
    (rate z).re = (3/2)*(1-‖z‖^2)/‖1-z‖^2 := by
  have hdz := nonzero_denom hz
  simp only [rate,Complex.mul_re,Complex.div_re,Complex.div_im,Complex.add_re,Complex.sub_re,
    Complex.add_im,Complex.sub_im,Complex.one_re,Complex.one_im,zero_add,zero_sub,
    ← Complex.normSq_eq_norm_sq]
  norm_num
  rw [Complex.normSq_apply z]
  field_simp [mt Complex.normSq_eq_zero.mp hdz]
  ring

theorem rate_re_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (rate z).re := by
  rw [rate_re hz]
  apply div_pos _ (sq_pos_of_pos (norm_pos_iff.mpr (nonzero_denom hz)))
  nlinarith [norm_nonneg z,mul_pos (by linarith : 0 < 1-‖z‖) (by linarith [norm_nonneg z] : 0<1+‖z‖)]

theorem rate_ratio {r : ℝ} (hr : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖rate z‖ / (rate z).re ≤ (1+r)^2/(1-r^2) := by
  have hzp := hz.trans_lt hr
  have hr' := (norm_nonneg _).trans hz
  have hD := norm_pos_iff.mpr (nonzero_denom hzp)
  have hn : ‖1+z‖ ≤ 1+r := (norm_add_le ..).trans (by simpa using hz)
  have hm : ‖1-z‖ ≤ 1+r := (norm_sub_le ..).trans (by simpa using hz)
  have h1 : 0 < 1-r^2 := by nlinarith [mul_pos (by linarith : 0<1-r) (by linarith : 0<1+r)]
  have h2 : 1-r^2 ≤ 1-‖z‖^2 := by nlinarith [mul_self_le_mul_self (norm_nonneg z) hz]
  rw [rate_re hzp]
  change ‖(3/2:ℂ)*((1+z)/(1-z))‖ / _ ≤ _
  rw [norm_mul,norm_div]
  norm_num
  have heq : (3/2*(‖1+z‖/‖1-z‖)) / ((3/2)*(1-‖z‖^2)/‖1-z‖^2) =
      ‖1+z‖*‖1-z‖/(1-‖z‖^2) := by field_simp
  rw [heq]
  apply div_le_div₀ (by positivity) _ h1 h2
  simpa [pow_two] using mul_le_mul hn hm (norm_nonneg _) (by linarith : 0 ≤ 1+r)

def response (l : ℂ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ q in (0:ℝ)..t, l*Complex.exp (-l*(max 0 (t-q):ℝ))*g q

private theorem kernel_norm (l : ℂ) (v : ℝ) :
    ‖Complex.exp (-l*(v:ℂ))‖ = exp (-l.re*v) := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

theorem response_bound {l : ℂ} (hl : 0 < l.re) {g : ℝ → ℂ} {t U : ℝ}
    (ht : 0 ≤ t) (hU : 0 ≤ U) (hg : ∀ s ∈ Icc 0 t, ‖g s‖ ≤ U) :
    ‖response l g t‖ ≤ ‖l‖/l.re*U := by
  let M := ‖l‖/l.re*U
  have hM : 0 ≤ M := mul_nonneg (div_nonneg (norm_nonneg _) hl.le) hU
  have hmass := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=t) (f:=fun q : ℝ => exp (-l.re*(t-q))*M)
    (f':=fun q : ℝ => exp (-l.re*(t-q))*(l.re*M))
    (fun s _ => by
      convert ((((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-l.re)).exp.mul_const M) using 1
      dsimp; ring)
    ((by fun_prop : Continuous _).intervalIntegrable ..)
  apply (intervalIntegral.norm_integral_le_of_norm_le ht (g:=fun q => exp (-l.re*(t-q))*(l.re*M)) ?_
    ((by fun_prop : Continuous _).intervalIntegrable ..)).trans
  · rw [hmass]
    simp only [sub_self,mul_zero,exp_zero,one_mul,sub_zero]
    linarith [mul_nonneg (exp_pos (-l.re*t)).le hM]
  · filter_upwards with q hq
    simp only [norm_mul,kernel_norm,max_eq_right (sub_nonneg.mpr hq.2)]
    dsimp [M]
    calc
      _ ≤ ‖l‖*exp (-l.re*(t-q))*U :=
        mul_le_mul_of_nonneg_left (hg q ⟨hq.1.le,hq.2⟩) (by positivity)
      _ = _ := by field_simp

theorem rate_norm {r : ℝ} (hr : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖rate z‖ ≤ (3/2)*((1+r)/(1-r)) := by
  have hD : 1-r ≤ ‖1-z‖ := by
    have h := norm_sub_norm_le (1:ℂ) z
    rw [norm_one] at h
    linarith
  have hn := norm_add_le (1:ℂ) z
  rw [norm_one] at hn
  simp only [rate,norm_mul,norm_div]
  norm_num
  gcongr <;> linarith [norm_nonneg z]

/-- The right half-plane is reached throughout the complex disk used for
sampling, including both real physical filters. -/
theorem response_holo {r : ℝ} (hr : r < 1) {t U : ℝ} (ht : 0 ≤ t)
    {g : ℝ → ℂ} (hg : AEStronglyMeasurable g volume) (hb : ∀ q, ‖g q‖ ≤ U) :
    DifferentiableOn ℂ (fun z => response (rate z) g t) (ball 0 r) := by
  have hrate : DifferentiableOn ℂ rate (ball 0 r) := by
    unfold rate
    apply (differentiableOn_const _).mul
    exact ((differentiableOn_const _).add differentiableOn_id).div
      ((differentiableOn_const _).sub differentiableOn_id) (fun z hz => nonzero_denom ((mem_ball_zero_iff.mp hz).trans hr))
  simp only [response,intervalIntegral.integral_of_le ht]
  refine Cubic.holomorphic_integral _ isOpen_ball _ ?_ ?_ (C:=(3/2)*((1+r)/(1-r))*U) ?_
  · intro z
    apply AEStronglyMeasurable.mul _ hg.restrict
    exact (by fun_prop : Continuous (fun q : ℝ => rate z * Complex.exp (-rate z * (max 0 (t-q):ℝ)))).aestronglyMeasurable
  · intro q
    apply DifferentiableOn.mul _ (differentiableOn_const _)
    exact hrate.mul ((hrate.neg.mul (differentiableOn_const _)).cexp)
  · intro z hz q
    have hzr := mem_ball_zero_iff.mp hz
    have he : exp (-(rate z).re * max 0 (t-q)) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (rate_re_pos (hzr.trans hr)).le) (le_max_left ..))
    simp only [norm_mul,kernel_norm]
    apply mul_le_mul _ (hb q) (norm_nonneg _)
      ((norm_nonneg (rate z)).trans (rate_norm hr hzr.le))
    exact (mul_le_of_le_one_right (norm_nonneg _) he).trans (rate_norm hr hzr.le)

/-- One bound on the complex filter works on both spans, for all ages and
every bounded measurable signal. -/
theorem response_on_disk {r : ℝ} (hr : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r)
    {g : ℝ → ℂ} {t U : ℝ} (ht : 0 ≤ t) (hU : 0 ≤ U) (hg : ∀ q ∈ Icc 0 t, ‖g q‖ ≤ U) :
    ‖response (rate z) g t‖ ≤ (1+r)^2/(1-r^2)*U :=
  (response_bound (rate_re_pos (hz.trans_lt hr)) ht hU hg).trans
    (mul_le_mul_of_nonneg_right (rate_ratio hr hz) hU)

/-- At a real sampling node this is the same from-rest response used in the
physical cascade, with the rate included in the driving term. -/
theorem response_real (x : ℝ) (g : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    response (rate x) (fun q => (g q:ℂ)) t =
      (Bilinear.response (realRate x) 0 (fun q => realRate x*g q) t : ℝ) := by
  rw [response,Bilinear.response_duhamel,rate_real,mul_zero,zero_add]
  rw [← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro q hq
  rw [uIcc_of_le ht] at hq
  simp only [max_eq_right (sub_nonneg.mpr hq.2),Complex.ofReal_mul,Complex.ofReal_exp,
    Complex.ofReal_neg,Complex.ofReal_sub]
  ring

/-- Sample any bounded holomorphic joint observable of the two filters
at a target pole. The same real rate at each node is applied to the entire
observable, even if its two spans share a history. -/
theorem sample_target {L r h U M : ℝ} (hL : 0 < L) (hr : |target L| < r)
    (hh : 0 < h) (hmax : h ≤ 1/7) (hsmall : h/r ≤ 1/2)
    (hdecay : (16*exp 1)*(h/r) ≤ exp (-1)) (hU : 1 ≤ U) (hM : 0 ≤ M) (D : ℕ) :
    ∃ (d : ℕ) (w pole : ℕ → ℝ), (∀ i ∈ Finset.range (d+1), pole i ∈ Icc 1 2) ∧
      (∑ i ∈ Finset.range (d+1), |w i|) ≤
        exp (((D:ℝ)+log U+M+D*log h⁻¹+2)*log (16*exp 1) + D*log h⁻¹) ∧
      ∀ F : ℂ → ℂ, DiffContOnCl ℂ (fun z => F (rate z)) (ball 0 r) →
        (∀ z ∈ sphere (0:ℂ) r, ‖F (rate z)‖ ≤ U) →
        ‖(∑ i ∈ Finset.range (d+1), (w i:ℂ)*F (pole i)) - F L‖ ≤
          exp (-M) + U*(|target L|/r)^(D+1)/(1-|target L|/r) := by
  let a := fun k : ℕ => (target L)^k
  have ha (j : ℕ) (_ : j ≤ D) : |a j| ≤ 1 := by
    rw [show a j = target L^j by rfl, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (target_abs hL).le
  have hUp : 0 ≤ U := by linarith
  obtain ⟨d,_,hn,hm,hf⟩ := CoefficientSampling.exists_rule ((abs_nonneg _).trans_lt hr) hh
    (by linarith) hsmall hdecay hU hM D a ha
  refine ⟨d,CoefficientSampling.weight d D h a,fun i => realRate (h*CoefficientSampling.node d i),
    fun i hi => rate_mem (by rw [abs_of_nonneg (hn i hi).1]; exact (hn i hi).2.trans hmax),hm,?_⟩
  intro F hFc hFb
  have hs := hf (fun z => F (rate z)) hFc hFb
  have ht := CoefficientSampling.taylor_error (abs_nonneg (target L)) hr hUp hFc hFb
    (z:=(target L:ℂ)) (by simp [Real.norm_eq_abs]) (D+1)
  rw [rate_real,rate_target hL] at ht
  have hsr : ∀ i, rate ((h:ℂ) * CoefficientSampling.node d i) =
      ((realRate (h*CoefficientSampling.node d i)):ℂ) := fun i => by rw [← Complex.ofReal_mul,rate_real]
  simp_rw [hsr] at hs
  simp only [a,Complex.ofReal_pow] at hs
  conv at ht => enter [1,1,2,2,k]; rw [mul_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add hs (by rwa [norm_sub_rev]))

end PredictiveMemory.BPhysical.FilterSampling
