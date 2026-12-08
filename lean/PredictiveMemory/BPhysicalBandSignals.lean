import PredictiveMemory.BPhysicalBandForcing
import PredictiveMemory.BPhysicalRateWords

/-! The finite-band filters at real poles. Their modal formula is exact
on the continuously driven physical coordinates installed in each row. -/
noncomputable section
open Set Real Finset MeasureTheory
namespace PredictiveMemory.BPhysical.BandForcing
open CubicExperiment MaskSpectrum ModeProducts DetectorSignals RateWords RootDetector ReturnGeometry

def single (m : Mode) (u : Input 1) (q : ℝ) := diff m (addresses u (now q))
def filteredMode (l : ℝ) (m : Mode) (u : Input 1) (t : ℝ) := Bilinear.response l 0 (fun q => l*single m u q) (now t)

def centeredY (p : ℕ) (x : ℝ) (b : Bool) (B : ℕ) (l : ℝ) (u : Input 1) (t z : ℝ) :=
  ∑ m : Limited B, a p x b m.val * filteredMode l m.val u t * z^(frequency m.val)

def bandY (p : ℕ) (x : ℝ) (b : Bool) (B : ℕ) (l : ℝ) (u : Input 1) (t z : ℝ) :=
  source p x u b 0+centeredY p x b B l u t z

theorem source_abs (p : ℕ) (x : ℝ) (u : Input 1) (b : Bool) : |source p x u b 0| ≤ 1 := by
  cases b
  · change |(build p x).χ (position u 0)| ≤ 1
    rw [abs_of_nonneg ((build p x).χbox _).1]; exact ((build p x).χbox _).2
  · simp [source,atom,velocity_zero]

theorem single_cont (m : Mode) (u : Input 1) : Continuous (single m u) := by
  have hs := trueWave_cont 0 0 u false m
  have eq : single m u = fun q => trueWave 0 0 u false m (now q)-scalarWave m 0 0 := funext fun q => diff_true u m _
  rw [eq]; exact (hs.comp (continuous_const.max continuous_id)).sub continuous_const

theorem single_bound (m : Mode) (u : Input 1) (t : ℝ) : |single m u t| ≤ 2 := by
  rw [single,diff_true]
  exact (abs_sub ..).trans (by linarith only [scalarWave_bound m (position u (now t)) (velocity u (now t)),scalarWave_bound m 0 0])

theorem filtered_cont (l : ℝ) (m : Mode) (u : Input 1) : Continuous (filteredMode l m u) := by
  let g := fun q : ℝ => exp (l*q)*(l*single m u q)
  have hm := single_cont m u
  have h : Continuous g := by dsimp [g]; fun_prop
  change Continuous (fun t => exp (-l*now t)*(0+∫ s in (0:ℝ)..now t,g s))
  have hn : Continuous now := continuous_const.max continuous_id
  exact (by fun_prop : Continuous (fun t => exp (-l*now t))).mul (continuous_const.add
    ((intervalIntegral.continuous_primitive (fun _ _ => h.intervalIntegrable ..) 0).comp hn))

theorem mode_bound {l : ℝ} (hl : 0 ≤ l) (m : Mode) (u : Input 1) (t : ℝ) : |filteredMode l m u t| ≤ 2 := by
  apply Bilinear.response_bound (le_max_left ..) (by norm_num : |(0:ℝ)| ≤ 2)
    ((continuous_const.mul (single_cont m u)).intervalIntegrable ..)
  intro q _; change |l*single m u q| ≤ _; rw [abs_mul,abs_of_nonneg hl]; exact mul_le_mul_of_nonneg_left (single_bound ..) hl

theorem filtered_signal (p : ℕ) (x : ℝ) (b : Bool) (B : ℕ) (l z : ℝ) (u : Input 1) (t : ℝ) :
    centeredY p x b B l u t z =
      Bilinear.response l 0 (fun q => l*signal p x b B z (addresses u (now q))) (now t) := by
  unfold Bilinear.response centeredY filteredMode signal
  simp only [Bilinear.response,zero_add]
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finset_sum]
  · rw [mul_sum]
    apply sum_congr rfl; intro m _
    let v := a p x b m.val*z^(frequency m.val)
    have eq (q : ℝ) : exp (l*q)*(l*(a p x b m.val*diff m.val (addresses u (now q))*z^(frequency m.val))) =
        v*(exp (l*q)*(l*single m.val u q)) := by dsimp [v,single]; ring
    simp_rw [eq,intervalIntegral.integral_const_mul]
    dsimp [v]; ring
  · intro m _
    change IntervalIntegrable (fun q => exp (l*q)*(l*(a p x b m.val*single m.val u q*z^(frequency m.val)))) _ _ _
    have h := single_cont m.val u; apply Continuous.intervalIntegrable; fun_prop

theorem untruncated_real (p : ℕ) (x : ℝ) (b : Bool) {l : ℝ} (hl : 0 < l) (u : Input 1) (t : ℝ) :
    Y p x u b l t = ((source p x u b 0+Bilinear.response l 0 (fun q => l*drive p x u b q) (now t):ℝ):ℂ) := by
  rw [Y,←FilterSampling.rate_target hl,←FilterSampling.rate_real,FilterSampling.response_real _ _ (t:=now t) (le_max_left ..),FilterSampling.rate_target hl]
  simp

private theorem drive_cont (p : ℕ) (x : ℝ) (b : Bool) (u : Input 1) : Continuous (drive p x u b) := by
  have hs : Continuous (position u) := (data_cont p x u false).fst
  have hv := velocity_continuous u
  have hχ := (build p x).χcont.comp hs
  have hsrc : Continuous (source p x u b) := by cases b; exact hχ; exact hχ.mul hv
  exact (hsrc.comp (continuous_const.max continuous_id)).sub continuous_const

theorem real_filter_error {p : ℕ} {R x : ℝ} (A : Budget p R) (hx : |x| ≤ R) (b : Bool) (B : ℕ)
    {l : ℝ} (hl : 0 < l) (u : Input 1) (t : ℝ) :
    ‖Y p x u b l t-(bandY p x b B l u t 1:ℂ)‖ ≤ 2*(exp (-A.c*(B:ℝ)^(Gevrey.order p)⁻¹)*A.M) := by
  let I := fun q => signal p x b B 1 (addresses u (now q))
  let G := drive p x u b
  let δ := 2*(exp (-A.c*(B:ℝ)^(Gevrey.order p)⁻¹)*A.M)
  have hM := zero_le_one.trans A.M_ge
  have hI : Continuous I := continuous_finset_sum _ (fun m _ => (continuous_const.mul (single_cont m.val u)).mul continuous_const)
  have hG : Continuous G := drive_cont ..
  have hdiff (q) : |G q-I q| ≤ δ := by
    rw [abs_sub_comm]
    exact signal_one_error A hx b B u (le_max_left ..)
  rw [untruncated_real p x b hl,bandY,filtered_signal,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    add_sub_add_left_eq_sub]
  change |Bilinear.response l 0 (fun q => l*G q) (now t)-Bilinear.response l 0 (fun q => l*I q) (now t)| ≤ δ
  have eq : Bilinear.response l 0 (fun q => l*G q) (now t)-Bilinear.response l 0 (fun q => l*I q) (now t) =
      Bilinear.response l 0 (fun q => l*(G q-I q)) (now t) := by
    simp only [Bilinear.response,zero_add,←mul_sub]
    congr 1
    rw [←intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable ..) ((by fun_prop : Continuous _).intervalIntegrable ..)]
    apply intervalIntegral.integral_congr; intro q _; dsimp only; ring
  rw [eq]
  apply Bilinear.response_bound (le_max_left ..) (by dsimp [δ]; rw [abs_zero]; positivity)
    ((continuous_const.mul (hG.sub hI)).intervalIntegrable ..)
  intro q _; change |l*(G q-I q)| ≤ _; rw [abs_mul,abs_of_pos hl]; exact mul_le_mul_of_nonneg_left (hdiff q) hl.le

end PredictiveMemory.BPhysical.BandForcing
