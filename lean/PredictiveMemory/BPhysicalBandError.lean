import PredictiveMemory.BPhysicalBandWordSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Replacing the original source masks by their finite-band centered
forcings costs one Gevrey tail per filtered coordinate. On a real pole,
the outer frequencies are charged in total, with no exponential growth. -/
noncomputable section
open Set Real Finset MeasureTheory
namespace PredictiveMemory.BPhysical.BandForcing
open CubicExperiment MaskSpectrum ModeProducts DetectorSignals RateWords RootDetector ReturnGeometry ReturnWords

private theorem wave_lipschitz (m : Mode) {s s' v v' δ : ℝ} (hs : |s-s'| ≤ δ) (hv : |v-v'| ≤ δ) :
    |scalarWave m s v-scalarWave m s' v'| ≤ ((2*π/8)*(frequency m:ℝ))*δ := by
  have bound : |angle m.1 s v-angle m.1 s' v'| ≤ ((2*π/8)*(frequency m:ℝ))*δ := by
    have eq : angle m.1 s v-angle m.1 s' v' = (2*π/8)*((m.1.1:ℝ)*(s-s')+(m.1.2:ℝ)*(v-v')) := by unfold angle coord; ring
    have z (i : ℤ) : |(i:ℝ)|=(i.natAbs:ℝ) := by
      cases i with
      | ofNat n => simp
      | negSucc n => simp [abs_of_nonpos (show -1 + -(n:ℝ) ≤ 0 by linarith [Nat.cast_nonneg n (α:=ℝ)])]
    rw [eq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*π/8),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,z,z]
    simp only [frequency,Gevrey.totalFreq,Nat.cast_add,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))
  unfold scalarWave
  split
  · exact (abs_sin_sub_sin_le ..).trans bound
  · exact (abs_cos_sub_cos_le ..).trans bound

private def originalY (p : ℕ) (x : ℝ) (b : Bool) (l : ℝ) (u : Input 1) (t : ℝ) :=
  source p x u b 0+Bilinear.response l 0 (fun q => l*drive p x u b q) (now t)

private def original (p : ℕ) (x : ℝ) (l : ℝ) (u : Input 1) (f : Bool) (m : Mode) (t : ℝ) :=
  if f then scalarWave m (originalY p x false l u t) (originalY p x true l u t)
  else scalarWave m (position u (now t)) (velocity u (now t))

private theorem original_eq (p : ℕ) (x : ℝ) {l : ℝ} (hl : 0 < l) (u : Input 1) (f : Bool) (m : Mode) (t : ℝ) :
    (original p x l u f m t:ℂ)=wave p x u f m l t := by
  cases f
  · rfl
  · simp only [original,wave,if_true,untruncated_real p x _ hl,complex_eq,originalY]

private theorem one_error {p : ℕ} {R x : ℝ} (A : Budget p R) (hx : |x| ≤ R) (S : ℕ) {l : ℝ} (hl : 0 < l)
    (u : Input 1) (f : Bool) (m : Mode) (t : ℝ) :
    |original p x l u f m t-realWave p x S l u f m t 1| ≤
      ((2*π/8)*(frequency m:ℝ))*(2*(exp (-A.c*(S:ℝ)^(Gevrey.order p)⁻¹)*A.M)) := by
  have h (b : Bool) := real_filter_error A hx b S hl u t
  simp only [untruncated_real p x _ hl,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  cases f
  · change |(_ : ℝ)-_| ≤ _; rw [show original p x l u false m t=realWave p x S l u false m t 1 from rfl,sub_self,abs_zero]
    have hM := zero_le_one.trans A.M_ge; positivity
  · exact wave_lipschitz m (h false) (h true)

theorem source_error {p K B : ℕ} {R x : ℝ} (A : Budget p R) (hx : |x| ≤ R) (W : Word K B) (S : ℕ)
    {l D : ℝ} (hl : 0 < l) (hD : 1 ≤ D) (u : Input 1) (a b : Bool → ℝ) (hab : ∀ i, a i ≤ b i)
    (hd : ∀ i, b i-a i ≤ D) :
    ‖analyticWord W p x u a b l - (bandWord W p x S l u a b 1:ℂ)‖ ≤
      (((2*π/8)*(2*(exp (-A.c*(S:ℝ)^(Gevrey.order p)⁻¹)*A.M)))*(B:ℝ))*D^(2*K) := by
  let E := (2*π/8)*(2*(exp (-A.c*(S:ℝ)^(Gevrey.order p)⁻¹)*A.M))
  have hM := zero_le_one.trans A.M_ge
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let f := fun j (i : Fin (W.slots j)) => original p x l u (W.filtered j i) (W.mode j i)
  let g := fun j (i : Fin (W.slots j)) t => realWave p x S l u (W.filtered j i) (W.mode j i) t 1
  let F := fun j => ∫ t in a (W.arm j)..b (W.arm j), ∏ i, f j i t
  let G := fun j => ∫ t in a (W.arm j)..b (W.arm j), ∏ i, g j i t
  have fc (j i) : Continuous (f j i) := by
    have c := Complex.continuous_re.comp (waveTime p x u (W.filtered j i) (W.mode j i) l)
    have eq : f j i = fun t => (wave p x u (W.filtered j i) (W.mode j i) l t).re := by
      funext t; rw [←original_eq p x hl]; rfl
    exact eq ▸ c
  have gc (j i) : Continuous (g j i) := realWave_cont ..
  have f1 (j i t) : |f j i t| ≤ 1 := by dsimp [f,original]; split <;> exact scalarWave_bound ..
  have g1 (j i t) : |g j i t| ≤ 1 := realWave_abs ..
  have integr (j : W.Index) (u' : ℝ → ℝ) {M : ℝ} (hb : ∀ t, |u' t| ≤ M) (hm : 0 ≤ M) :
      |∫ t in a (W.arm j)..b (W.arm j),u' t| ≤ M*D := by
    rw [←Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => hb t)).trans
    rw [abs_of_nonneg (sub_nonneg.mpr (hab _))]; exact mul_le_mul_of_nonneg_left (hd _) hm
  have bound (j : W.Index) (U : Fin (W.slots j) → ℝ → ℝ) (hu : ∀ i t, |U i t| ≤ 1) :
      |∫ t in a (W.arm j)..b (W.arm j),∏ i,U i t| ≤ D := by
    simpa using integr j _ (fun t => by rw [Finset.abs_prod]; exact prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => hu i t)) zero_le_one
  have rel (j) : |F j-G j| ≤ (E*(RateWords.price W j:ℝ))*D := by
    unfold F G
    rw [←intervalIntegral.integral_sub ((continuous_finset_prod _ fun i _ => fc j i).intervalIntegrable ..)
      ((continuous_finset_prod _ fun i _ => gc j i).intervalIntegrable ..)]
    apply integr _ _ _ (by positivity)
    intro t
    have he (i : Fin (W.slots j)) : |f j i t-g j i t| ≤ (E*(frequency (W.mode j i):ℝ))*1 := by
      exact (one_error A hx S hl u (W.filtered j i) (W.mode j i) t).trans_eq (by dsimp [E]; ring)
    have h := prod_error univ (fun i => f j i t) (fun i => g j i t) (fun _ => 1)
      (fun i => E*(frequency (W.mode j i):ℝ)) (fun _ => zero_le_one) (fun _ => by positivity) (fun i => f1 j i t) (fun i => g1 j i t) he
    simpa [RateWords.price,←mul_sum] using h
  have es := prod_error univ F G (fun _ => D) (fun j => E*(RateWords.price W j:ℝ)) (fun _ => zero_le_one.trans hD)
    (fun _ => by positivity) (fun j => bound j _ (f1 j)) (fun j => bound j _ (g1 j)) rel
  have eq : analyticWord W p x u a b l = ((∏ j,F j:ℝ):ℂ) := by
    unfold analyticWord integrand
    rw [Complex.ofReal_prod]; apply prod_congr rfl; intro j _
    change _= ((∫ t in a (W.arm j)..b (W.arm j),∏ i, f j i t:ℝ):ℂ)
    rw [←intervalIntegral.integral_ofReal]; apply intervalIntegral.integral_congr; intro t _
    dsimp only; rw [Complex.ofReal_prod]; apply prod_congr rfl; intro i _; exact (original_eq p x hl u ..).symm
  rw [eq,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  apply es.trans
  simp only [prod_const,card_univ,←mul_sum,←Nat.cast_sum]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast W.freq_le) hE) (pow_le_pow_right₀ hD W.size_le)
    (pow_nonneg (zero_le_one.trans hD) _) (mul_nonneg hE (Nat.cast_nonneg _))

end PredictiveMemory.BPhysical.BandForcing
