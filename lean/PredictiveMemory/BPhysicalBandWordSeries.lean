import PredictiveMemory.BPhysicalBandSignals
import PredictiveMemory.BPhysicalSeriesWaves
import PredictiveMemory.BPhysicalRateSampling

/-! The complete finite-band real word as a weighted power series in the
common filter attenuation. Its norm is uniform over all previous history. -/
noncomputable section
open Set Real Finset MeasureTheory
namespace PredictiveMemory.BPhysical.BandForcing
open CubicExperiment MaskSpectrum ModeProducts DetectorSignals RateWords RootDetector ReturnGeometry ReturnWords WeightedSeries

def realWave (p : ℕ) (x : ℝ) (B : ℕ) (l : ℝ) (u : Input 1) (filtered : Bool) (m : Mode) (t z : ℝ) : ℝ :=
  if filtered then scalarWave m (bandY p x false B l u t z) (bandY p x true B l u t z)
  else scalarWave m (position u (now t)) (velocity u (now t))

def bandWord {K B : ℕ} (W : Word K B) (p : ℕ) (x : ℝ) (S : ℕ) (l : ℝ) (u : Input 1) (a b : Bool → ℝ) (z : ℝ) :=
  ∏ j, ∫ t in a (W.arm j)..b (W.arm j), ∏ i, realWave p x S l u (W.filtered j i) (W.mode j i) t z

theorem realWave_abs (p : ℕ) (x : ℝ) (B : ℕ) (l : ℝ) (u : Input 1) (f : Bool) (m : Mode) (t z : ℝ) :
    |realWave p x B l u f m t z| ≤ 1 := by cases f <;> exact scalarWave_bound ..

theorem realWave_cont (p : ℕ) (x : ℝ) (B : ℕ) (l : ℝ) (u : Input 1) (f : Bool) (m : Mode) (z : ℝ) :
    Continuous (fun t => realWave p x B l u f m t z) := by
  have h (b) : Continuous (fun t => bandY p x b B l u t z) :=
    continuous_const.add (continuous_finset_sum _ (fun i _ => (continuous_const.mul (filtered_cont ..)).mul continuous_const))
  have hs : Continuous (position u) := (data_cont p x u false).fst
  have hv := velocity_continuous u
  have hn : Continuous now := continuous_const.max continuous_id
  cases f <;> simp only [realWave,if_true,Bool.false_eq_true,if_false,scalarWave,angle,coord] <;> split <;> fun_prop

def signalCap (M : ℝ) := 1+2*M

def bandFamily {p : ℕ} {R x : ℝ} (A : Budget p R) (hx : |x| ≤ R) (b : Bool) (S : ℕ) {l : ℝ}
    (hl : 0 ≤ l) (u : Input 1) :
    Family A.c (Gevrey.order p)⁻¹ (signalCap A.M) (fun t z => (bandY p x b S l u t z:ℂ)) := by
  let β := (Gevrey.order p)⁻¹
  have hβ : 0 < β := inv_pos.mpr (zero_lt_one.trans_le (Gevrey.Family.order_one p))
  let U := fun m : Limited S => (2*|a p x b m.val|)*weight A.c β (frequency m.val)
  let f := fun (m : Limited S) (t z : ℝ) => ((a p x b m.val*filteredMode l m.val u t:ℝ):ℂ)*(z:ℂ)^frequency m.val
  have F (m : Limited S) : Family A.c β (U m) (f m) := by
    apply Family.monomial _ _ (Complex.continuous_ofReal.comp (continuous_const.mul (filtered_cont ..))).measurable
    intro t; change ‖((a p x b m.val*filteredMode l m.val u t:ℝ):ℂ)‖ ≤ _; rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (mode_bound hl m.val u t) (abs_nonneg _)
  let V := Family.finiteSum univ f U A.c_pos.le hβ F
  let C := Family.constant (c:=A.c) hβ (fun _ => (source p x u b 0:ℂ)) measurable_const
    (fun _ => (by simpa [Real.norm_eq_abs] using source_abs p x u b : ‖(source p x u b 0:ℂ)‖ ≤ 1))
  refine ((Family.add A.c_pos.le C V).weaken ?_).congr ?_
  · dsimp [signalCap,U]
    simp only [mul_assoc,←mul_sum]
    have hm := mul_le_mul_of_nonneg_left (A.finite_weight hx (sourceKind b) S) (by norm_num : (0:ℝ)≤2)
    change 1+2*(∑ m : Limited S, |a p x b m.val| *weight A.c β (frequency m.val)) ≤ _
    exact add_le_add le_rfl hm
  · intro t z; simp [f,bandY,centeredY]

def waveFamily {p : ℕ} {R x : ℝ} (A : Budget p R) (hx : |x| ≤ R) (S : ℕ) {l : ℝ}
    (hl : 0 ≤ l) (u : Input 1) (f : Bool) (m : Mode) :
    Family A.c (Gevrey.order p)⁻¹ (exp (frequencyCost (signalCap A.M)*(frequency m:ℝ)))
      (fun t z => (realWave p x S l u f m t z:ℂ)) := by
  have hp := Gevrey.Family.order_one p
  have hβ := inv_pos.mpr (zero_lt_one.trans_le hp)
  cases f
  · apply (Family.constant hβ (fun t => (realWave p x S l u false m t 0:ℂ))
      (Complex.continuous_ofReal.comp (realWave_cont ..)).measurable
      (fun t => (by simpa [Real.norm_eq_abs] using realWave_abs p x S l u false m t 0 : ‖((realWave p x S l u false m t 0:ℝ):ℂ)‖ ≤ 1))).weaken
    apply one_le_exp; unfold frequencyCost signalCap
    have h := A.M_ge; positivity
  · exact (Family.waveFamily A.c_pos.le hβ (inv_le_one_of_one_le₀ hp)
      (bandFamily A hx false S hl u) (bandFamily A hx true S hl u) m).congr
      (fun t z => complex_eq m _ _)

def wordCap (K B : ℕ) (M D : ℝ) := D^(2*K)*exp (frequencyCost (signalCap M)*(B:ℝ))

def wordFamily {p K B : ℕ} {R x : ℝ} (A : Budget p R) (hx : |x| ≤ R) (W : Word K B) (S : ℕ)
    {l D : ℝ} (hl : 0 ≤ l) (hD : 1 ≤ D) (u : Input 1) (a b : Bool → ℝ)
    (hab : ∀ i, a i ≤ b i) (hd : ∀ i, b i-a i ≤ D) :
    Family A.c (Gevrey.order p)⁻¹ (wordCap K B A.M D) (fun _ z => (bandWord W p x S l u a b z:ℂ)) := by
  let β := (Gevrey.order p)⁻¹
  have hp := Gevrey.Family.order_one p
  have hβ : 0 < β := inv_pos.mpr (zero_lt_one.trans_le hp)
  have hβ' : β ≤ 1 := inv_le_one_of_one_le₀ hp
  let G := frequencyCost (signalCap A.M)
  have hG : 0 ≤ G := by dsimp [G,frequencyCost,signalCap]; have h := A.M_ge; positivity
  let f := fun j (i : Fin (W.slots j)) (t z : ℝ) => (realWave p x S l u (W.filtered j i) (W.mode j i) t z:ℂ)
  let m := fun j (i : Fin (W.slots j)) => frequency (W.mode j i)
  let U := fun j => exp (G*(RateWords.price W j:ℝ))
  have FF (j) : Family A.c β (U j) (fun t z => ∏ i, f j i t z) := by
    apply (Family.finiteProduct univ (fun i => f j i) (fun i => exp (G*(m j i:ℝ))) A.c_pos.le hβ hβ'
      (fun i => waveFamily A hx S hl u (W.filtered j i) (W.mode j i))).weaken
    dsimp [U,RateWords.price,m]
    rw [←Real.exp_sum,←mul_sum,Nat.cast_sum]
  let I := fun (j : W.Index) (_t z : ℝ) => ∫ q in a (W.arm j)..b (W.arm j), ∏ i, f j i q z
  have II (j) : Family A.c β (D*U j) (I j) := by
    let μ := volume.restrict (Set.Ioc (a (W.arm j)) (b (W.arm j)))
    refine (((FF j).integrate A.c_pos.le μ).weaken ?_).congr ?_
    · dsimp [μ]; rw [Measure.real_def,Measure.restrict_apply_univ,Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (hab _))]
      exact mul_le_mul_of_nonneg_right (hd _) (exp_pos _).le
    · intro t z; exact (intervalIntegral.integral_of_le (hab _)).symm
  refine ((Family.finiteProduct univ I (fun j => D*U j) A.c_pos.le hβ hβ' II).weaken ?_).congr ?_
  · dsimp only [wordCap,U]
    rw [prod_mul_distrib,prod_const,card_univ,←Real.exp_sum,←mul_sum,←Nat.cast_sum]
    exact mul_le_mul (pow_le_pow_right₀ hD W.size_le)
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast W.freq_le) hG)) (exp_pos _).le
      (pow_nonneg (zero_le_one.trans hD) _)
  · intro t z; dsimp only [I,f,bandWord]; rw [Complex.ofReal_prod]
    apply prod_congr rfl; intro j _; rw [←intervalIntegral.integral_ofReal]; simp only [Complex.ofReal_prod]

end PredictiveMemory.BPhysical.BandForcing
