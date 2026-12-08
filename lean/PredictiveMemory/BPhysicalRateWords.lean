import PredictiveMemory.BPhysicalReturnWords
import PredictiveMemory.BPhysicalWaveTube

/-! Sampling the same pole on both true return filters for a full finite
word, including its complete prior history, with a total-frequency bound
on the holomorphic continuation. -/
noncomputable section
open Set Real MeasureTheory Metric Finset
namespace PredictiveMemory.BPhysical.RateWords
open MaskSpectrum DetectorSignals ReturnWords CubicExperiment

def now (t : ℝ) := max 0 t
def drive (p : ℕ) (x : ℝ) (u : Input 1) (b : Bool) (q : ℝ) :=
  source p x u b (now q)-source p x u b 0

private theorem sourceCont (p : ℕ) (x : ℝ) (u : Input 1) (b : Bool) : Continuous (source p x u b) := by
  have hs := (data_cont p x u false).fst
  have hv := velocity_continuous u
  have hp : Continuous (position u) := hs
  have hχ := (RootDetector.build p x).χcont.comp hp
  cases b
  · exact hχ
  · exact hχ.mul hv

private theorem driveCont (p : ℕ) (x : ℝ) (u : Input 1) (b : Bool) : Continuous (drive p x u b) :=
  ((sourceCont ..).comp (continuous_const.max continuous_id)).sub continuous_const

private theorem srcBound (p : ℕ) (x : ℝ) (u : Input 1) (b : Bool) {q : ℝ} (hq : 0 ≤ q) : |source p x u b q| ≤ 1 := by
  let D := RootDetector.build p x
  have ch : |D.χ (position u q)| ≤ 1 := by rw [abs_of_nonneg (D.χbox _).1]; exact (D.χbox _).2
  have ⟨h₁,h₂⟩ := address_bounds u hq
  have hv : |velocity u q| ≤ 1 := (abs_sub ..).trans (by linarith only [h₁,h₂])
  cases b
  · exact ch
  · change |D.χ (position u q)*velocity u q| ≤ 1
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans ch

theorem driveBound (p : ℕ) (x : ℝ) (u : Input 1) (b : Bool) (t : ℝ) : |drive p x u b t| ≤ 2 :=
  (abs_sub ..).trans (by linarith only [srcBound p x u b (q:=now t) (le_max_left ..),srcBound p x u b (q:=0) le_rfl])

def Y (p : ℕ) (x : ℝ) (u : Input 1) (b : Bool) (l : ℂ) (t : ℝ) : ℂ :=
  (source p x u b 0:ℂ)+FilterSampling.response l (fun q => (drive p x u b q:ℂ)) (now t)

private theorem responseTime (l : ℂ) {g : ℝ → ℂ} (hg : Continuous g) :
    Continuous (fun t => FilterSampling.response l g (now t)) := by
  let G := fun q : ℝ => Complex.exp (l*(q:ℂ))*g q
  have Gcont : Continuous G := by dsimp [G]; fun_prop
  have eq (t : ℝ) : FilterSampling.response l g (now t) =
      (l*Complex.exp (-l*(now t:ℂ))) * ∫ q in (0:ℝ)..now t, G q := by
    unfold FilterSampling.response
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro q hq
    rw [Set.uIcc_of_le (le_max_left ..)] at hq
    dsimp [G]; rw [max_eq_right (sub_nonneg.mpr hq.2), Complex.ofReal_sub]
    rw [show -l*((now t:ℂ)-q) = -l*(now t:ℂ) + l*q by ring,Complex.exp_add]; ring
  simp_rw [eq]
  have hnow : Continuous now := continuous_const.max continuous_id
  exact (continuous_const.mul (by fun_prop)).mul ((intervalIntegral.continuous_primitive (fun _ _ => Gcont.intervalIntegrable ..) 0).comp hnow)

theorem Y_time (p : ℕ) (x : ℝ) (u : Input 1) (b : Bool) (l : ℂ) : Continuous (Y p x u b l) :=
  continuous_const.add (responseTime l (Complex.continuous_ofReal.comp (driveCont ..)))

def yCap (r : ℝ) := 2 + ((1+r)^2/(1-r^2))*2

theorem cap_two {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) : 2 ≤ yCap r := by
  have hD : 0 < 1-r^2 := by nlinarith only [mul_pos (sub_pos.mpr hr') (show 0 < 1+r by linarith)]
  unfold yCap; linarith only [div_nonneg (sq_nonneg (1+r)) hD.le]

theorem Y_bound (p : ℕ) (x : ℝ) (u : Input 1) (b : Bool) {r : ℝ} (hr : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r)
    (t : ℝ) : ‖Y p x u b (FilterSampling.rate z) t‖ ≤ yCap r := by
  have h := FilterSampling.response_on_disk hr hz (t:=now t) (le_max_left ..) (by norm_num : (0:ℝ) ≤ 2)
    (g:=fun q => (drive p x u b q:ℂ)) (fun q _ => by simpa [Real.norm_eq_abs] using driveBound p x u b q)
  apply (norm_add_le ..).trans
  rw [Complex.norm_real,Real.norm_eq_abs]
  dsimp [yCap]; linarith only [h,srcBound p x u b (q:=0) le_rfl]

theorem Y_holo (p : ℕ) (x : ℝ) (u : Input 1) (b : Bool) {r : ℝ} (hr : r < 1) (t : ℝ) :
    DifferentiableOn ℂ (fun z => Y p x u b (FilterSampling.rate z) t) (ball 0 r) := by
  apply (differentiableOn_const _).add
  apply FilterSampling.response_holo hr (le_max_left ..) (Complex.continuous_ofReal.comp (driveCont p x u b)).aestronglyMeasurable
    (U:=2) (fun q => by simpa [Real.norm_eq_abs] using driveBound p x u b q)

theorem Y_at_target (p : ℕ) (x : ℝ) (u : Input 1) (b : Bool) {t : ℝ} (ht : 0 ≤ t) :
    Y p x u b RootDetector.rate t = ((if b then (data p x u true t).2 else (data p x u true t).1 : ℝ):ℂ) := by
  rw [centered p x u b]
  have htgt := FilterSampling.rate_target RootDetector.rate_pos
  rw [Y,now,max_eq_right ht,←htgt,←FilterSampling.rate_real,FilterSampling.response_real _ _ ht,htgt]
  push_cast
  congr 2
  rw [Bilinear.response_duhamel,Bilinear.response_duhamel]
  congr 1
  apply intervalIntegral.integral_congr
  intro q hq
  rw [Set.uIcc_of_le ht] at hq
  simp [drive,now,max_eq_right hq.1]

def wave (p : ℕ) (x : ℝ) (u : Input 1) (f : Bool) (m : Mode) (l : ℂ) (t : ℝ) : ℂ :=
  if f then complexWave m (Y p x u false l t) (Y p x u true l t)
  else (scalarWave m (position u (now t)) (velocity u (now t)):ℂ)

theorem waveTime (p : ℕ) (x : ℝ) (u : Input 1) (f : Bool) (m : Mode) (l : ℂ) :
    Continuous (wave p x u f m l) := by
  have yc := Y_time p x u false l
  have yd := Y_time p x u true l
  have hs : Continuous (position u) := (data_cont p x u false).fst
  have hv := velocity_continuous u
  have hn : Continuous now := continuous_const.max continuous_id
  cases f
  · change Continuous (fun t => (scalarWave m (position u (now t)) (velocity u (now t)):ℂ))
    unfold scalarWave angle coord; split <;> fun_prop
  · change Continuous (fun t => complexWave m (Y p x u false l t) (Y p x u true l t))
    unfold complexWave complexAngle; split <;> fun_prop

theorem waveHolo (p : ℕ) (x : ℝ) (u : Input 1) (f : Bool) (m : Mode) {r : ℝ} (hr : r < 1) (t : ℝ) :
    DifferentiableOn ℂ (fun z => wave p x u f m (FilterSampling.rate z) t) (ball 0 r) := by
  cases f
  · exact differentiableOn_const _
  · exact holo_param (Y_holo p x u false hr t) (Y_holo p x u true hr t) m

theorem waveBound (p : ℕ) (x : ℝ) (u : Input 1) (f : Bool) (m : Mode) {r : ℝ} (hr : r < 1) {z : ℂ}
    (hz : ‖z‖ ≤ r) (t : ℝ) : ‖wave p x u f m (FilterSampling.rate z) t‖ ≤
      exp (frequencyCost (yCap r)*(frequency m:ℝ)) := by
  cases f
  · change ‖(scalarWave m _ _:ℂ)‖ ≤ _
    rw [Complex.norm_real,Real.norm_eq_abs]
    apply (scalarWave_bound ..).trans (one_le_exp ?_)
    have h := cap_two ((norm_nonneg _).trans hz) hr
    unfold frequencyCost; positivity
  · exact complex_bound m (Y_bound p x u false hr hz t) (Y_bound p x u true hr hz t)

theorem wave_target (p : ℕ) (x : ℝ) (u : Input 1) (f : Bool) (m : Mode) {t : ℝ} (ht : 0 ≤ t) :
    wave p x u f m RootDetector.rate t = (trueWave p x u f m t:ℂ) := by
  cases f
  · simp [wave,trueWave,now,data,max_eq_right ht]
  · simp only [wave,if_true,Y_at_target p x u _ ht,Bool.false_eq_true,if_false,complex_eq]
    rfl

end PredictiveMemory.BPhysical.RateWords
