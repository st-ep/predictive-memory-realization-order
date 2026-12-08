import PredictiveMemory.BPhysicalRateWords

/-! The rate sampler acts once on a complete word over both spans. Its
analytic bound charges the sum of all frequencies, and charges the finite
span length once per integral. -/
noncomputable section
open Set Real MeasureTheory Metric Finset
namespace PredictiveMemory.BPhysical.RateWords
open CubicExperiment MaskSpectrum ReturnWords

def integrand {K B : ℕ} (W : Word K B) (j : W.Index) (p : ℕ) (x : ℝ) (u : Input 1) (L : ℂ) (t : ℝ) :=
  ∏ i, wave p x u (W.filtered j i) (W.mode j i) L t

def analyticWord {K B : ℕ} (W : Word K B) (p : ℕ) (x : ℝ) (u : Input 1) (l h : Bool → ℝ) (L : ℂ) :=
  ∏ j, ∫ t in l (W.arm j)..h (W.arm j), integrand W j p x u L t

def price {K B : ℕ} (W : Word K B) (j : W.Index) := ∑ i, frequency (W.mode j i)

theorem integrand_bound {K B : ℕ} (W : Word K B) (j : W.Index) (p : ℕ) (x : ℝ) (u : Input 1)
    {r : ℝ} (hr : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) (t : ℝ) :
    ‖integrand W j p x u (FilterSampling.rate z) t‖ ≤ exp (frequencyCost (yCap r)*(price W j:ℝ)) := by
  unfold integrand price
  rw [norm_prod,Nat.cast_sum,mul_sum,Real.exp_sum]
  exact prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => waveBound p x u _ _ hr hz t

theorem analyticWord_holo {K B : ℕ} (W : Word K B) (p : ℕ) (x : ℝ) (u : Input 1) (l h : Bool → ℝ)
    (hlh : ∀ i, l i ≤ h i) {r : ℝ} (hr : r < 1) :
    DifferentiableOn ℂ (fun z => analyticWord W p x u l h (FilterSampling.rate z)) (ball 0 r) := by
  unfold analyticWord
  apply DifferentiableOn.fun_finset_prod (u:=univ) (f:=fun j z => ∫ t in l (W.arm j)..h (W.arm j), integrand W j p x u (FilterSampling.rate z) t)
  intro j _
  simp only [intervalIntegral.integral_of_le (hlh (W.arm j))]
  apply Cubic.holomorphic_integral _ isOpen_ball
  · intro z
    exact (continuous_finset_prod _ fun i _ => waveTime p x u (W.filtered j i) (W.mode j i) _).aestronglyMeasurable
  · intro t
    exact DifferentiableOn.fun_finset_prod (u:=univ) (f:=fun i z => wave p x u (W.filtered j i) (W.mode j i) (FilterSampling.rate z) t) fun i _ => waveHolo p x u (W.filtered j i) (W.mode j i) hr t
  · intro z hz t
    exact integrand_bound W j p x u hr (mem_ball_zero_iff.mp hz).le t

def priceU (K B : ℕ) (r D : ℝ) := D^(2*K)*exp (frequencyCost (yCap r)*(B:ℝ))

theorem analyticWord_bound {K B : ℕ} (W : Word K B) (p : ℕ) (x : ℝ) (u : Input 1) (l h : Bool → ℝ)
    {D r : ℝ} (hD : 1 ≤ D) (hlh : ∀ i, l i ≤ h i) (hs : ∀ i, h i-l i ≤ D)
    (hr : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖analyticWord W p x u l h (FilterSampling.rate z)‖ ≤ priceU K B r D := by
  have cost : 0 ≤ frequencyCost (yCap r) := by
    unfold frequencyCost; have h := cap_two ((norm_nonneg _).trans hz) hr; positivity
  have arm (j : W.Index) : ‖∫ t in l (W.arm j)..h (W.arm j), integrand W j p x u (FilterSampling.rate z) t‖ ≤
      D*exp (frequencyCost (yCap r)*(price W j:ℝ)) := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => integrand_bound W j p x u hr hz t)).trans
    rw [abs_of_nonneg (sub_nonneg.mpr (hlh _)),mul_comm D]
    exact mul_le_mul_of_nonneg_left (hs _) (exp_pos _).le
  unfold analyticWord priceU
  rw [norm_prod]
  apply (prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => arm j)).trans
  rw [prod_mul_distrib,prod_const,card_univ,←Real.exp_sum,←mul_sum,←Nat.cast_sum]
  exact mul_le_mul (pow_le_pow_right₀ hD W.size_le)
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast W.freq_le) cost)) (exp_pos _).le
    (pow_nonneg (zero_le_one.trans hD) _)

theorem analyticWord_target {K B : ℕ} (W : Word K B) (p : ℕ) (x : ℝ) (u : Input 1) (l h : Bool → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hlh : ∀ i, l i ≤ h i) :
    analyticWord W p x u l h RootDetector.rate = (W.eval p x u l h:ℂ) := by
  unfold analyticWord Word.eval
  push_cast
  apply prod_congr rfl; intro j _
  rw [←intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr; intro t ht
  rw [Set.uIcc_of_le (hlh _)] at ht
  dsimp only [integrand]
  rw [Complex.ofReal_prod]
  apply prod_congr rfl; intro i _
  exact wave_target p x u _ _ ((hl _).trans ht.1)

theorem rate_rule {r h D M : ℝ} {K B : ℕ} (hD : 1 ≤ D) (hr : |FilterSampling.target RootDetector.rate| < r)
    (hr' : r < 1) (hh : 0 < h) (hmax : h ≤ 1/7) (hsmall : h/r ≤ 1/2)
    (hdecay : (16*exp 1)*(h/r) ≤ exp (-1)) (hM : 0 ≤ M) (n : ℕ) :
    let U := priceU K B r D
    ∃ (d : ℕ) (w pole : ℕ → ℝ), (∀ i ∈ range (d+1), pole i ∈ Set.Icc 1 2) ∧
      (∑ i ∈ range (d+1), |w i|) ≤ exp (((n:ℝ)+log U+M+n*log h⁻¹+2)*log (16*exp 1)+n*log h⁻¹) ∧
      ∀ (W : Word K B) (p : ℕ) (x : ℝ) (u : Input 1) (a b : Bool → ℝ),
        (∀ j, 0 ≤ a j) → (∀ j, a j ≤ b j) → (∀ j, b j-a j ≤ D) →
        ‖(∑ i ∈ range (d+1), (w i:ℂ)*analyticWord W p x u a b (pole i))-(W.eval p x u a b:ℂ)‖ ≤
          exp (-M)+U*(|FilterSampling.target RootDetector.rate|/r)^(n+1)/(1-|FilterSampling.target RootDetector.rate|/r) := by
  let U := priceU K B r D
  have hr₀ := (abs_nonneg _).trans_lt hr
  have hU : 1 ≤ U := by
    unfold U priceU
    apply one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD)
    apply one_le_exp
    unfold frequencyCost
    have h₂ := cap_two hr₀.le hr'
    positivity
  obtain ⟨d,w,v,hv,hw,he⟩ := FilterSampling.sample_target RootDetector.rate_pos hr hh hmax hsmall hdecay hU hM n
  refine ⟨d,w,v,hv,hw,?_⟩
  intro W p x u a b ha hb hd
  rw [←analyticWord_target W p x u a b ha hb]
  apply he
  · let r' := (r+1)/2
    have hlt : r < r' := by dsimp [r']; linarith
    exact (analyticWord_holo W p x u a b hb (r:=r') (by dsimp [r']; linarith)).diffContOnCl_ball
      (closedBall_subset_ball hlt)
  · intro z hz
    exact analyticWord_bound W p x u a b hD hb hd hr' (mem_sphere_zero_iff_norm.mp hz).le

end PredictiveMemory.BPhysical.RateWords
