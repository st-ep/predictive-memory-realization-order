import PredictiveMemory.BPhysicalFourierBudget
import PredictiveMemory.BPhysicalWaveTube
import PredictiveMemory.BPhysicalFilterForcing

/-! A finite Gevrey cutoff in the centered mask forcing. Each sampled pole
uses these two explicit normalized holomorphic functions from rest. -/
noncomputable section
open Set Real Finset
namespace PredictiveMemory.BPhysical.BandForcing
open MaskSpectrum ModeProducts DetectorSignals CubicExperiment RootDetector ReturnGeometry TubeFunction

def sourceKind (b : Bool) : Kind := if b then .velocity else .mass
def a (p : ℕ) (x : ℝ) (b : Bool) (m : Mode) := scalarCoeff p x (sourceKind b) m
def diff (m : Mode) (q : State 2) := (addressWave m).val q-(addressWave m).val 0

def signal (p : ℕ) (x : ℝ) (b : Bool) (B : ℕ) (z : ℝ) (q : State 2) :=
  ∑ m : Limited B, a p x b m.val * diff m.val q * z^(frequency m.val)

theorem cost_pos : 0 ≤ frequencyCost 6 := by unfold frequencyCost; positivity

theorem diff_zero (m : Mode) (h : frequency m = 0) (q : State 2) : diff m q = 0 := by
  obtain ⟨⟨i,j⟩,b⟩ := m
  change i.natAbs+j.natAbs=0 at h
  obtain ⟨hi,hj⟩ := Nat.add_eq_zero_iff.mp h
  obtain rfl := Int.natAbs_eq_zero.mp hi
  obtain rfl := Int.natAbs_eq_zero.mp hj
  cases b <;> simp [diff,addressWave,affineWave,scalarWave,angle]

theorem address_at_zero (u : Input 1) : addresses u 0=0 := by
  ext1 i; fin_cases i <;> simp [addresses]

theorem diff_true (u : Input 1) (m : Mode) (t : ℝ) :
    diff m (addresses u t)= scalarWave m (position u t) (velocity u t)-scalarWave m 0 0 := by
  rw [diff,addressWave_val,←address_at_zero u,addressWave_val,position_zero,velocity_zero]

theorem signal_one_error {p : ℕ} {R x : ℝ} (A : Budget p R) (hx : |x| ≤ R) (b : Bool)
    (B : ℕ) (u : Input 1) {t : ℝ} (ht : 0 ≤ t) :
    |signal p x b B 1 (addresses u t) - (source p x u b t-source p x u b 0)| ≤
      2*(exp (-A.c*(B:ℝ)^(Gevrey.order p)⁻¹)*A.M) := by
  let v (t : ℝ) := ∑ m : Limited B, a p x b m.val*scalarWave m.val (position u t) (velocity u t)
  have aerr (q : ℝ) (hq : 0 ≤ q) :
      |v q-source p x u b q| ≤ exp (-A.c*(B:ℝ)^(Gevrey.order p)⁻¹)*A.M := by
    rw [abs_sub_comm]
    obtain ⟨hs,hv⟩ := data_box p x u false hq
    exact A.finite_error hx (sourceKind b) hs hv B
  have eq : signal p x b B 1 (addresses u t) = v t-v 0 := by
    unfold signal v
    simp only [one_pow,mul_one,diff_true,position_zero,velocity_zero,mul_sub,sum_sub_distrib]
  rw [eq,show v t-v 0-(source p x u b t-source p x u b 0)=(v t-source p x u b t)-(v 0-source p x u b 0) by ring]
  apply (abs_sub ..).trans; linarith only [aerr t ht,aerr 0 le_rfl]

def coeff (p : ℕ) (x : ℝ) (b : Bool) (z l : ℝ) (m : Mode) :=
  if frequency m = 0 then 0 else 8192*l*a p x b m*z^(frequency m)

def normCap (m : Mode) := 2*exp (frequencyCost 6*(frequency m:ℝ))

private def combining {n : ℕ} {J : Type*} [Fintype J] (B c : J → ℝ) (f : (j : J) → TubeFunction n (B j)) :
    TubeFunction n (∑ j, |c j| * B j) where
  val q := ∑ j, c j*(f j).val q
  ext q := ∑ j, (c j:ℂ)*(f j).ext q
  holo := DifferentiableOn.fun_sum fun j _ => (differentiableOn_const _).mul (f j).holo
  bound q hq := by
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro j _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left ((f j).bound q hq) (abs_nonneg _)
  real_eq q hq := by simp [fun j => (f j).real_eq q hq]

def raw (p : ℕ) (x : ℝ) (b : Bool) (B : ℕ) (z l : ℝ) :=
  combining (fun m : Limited B => normCap m.val) (fun m => coeff p x b z l m.val) (fun m => (addressWave m.val).centered)

theorem raw_val (p : ℕ) (x : ℝ) (b : Bool) (B : ℕ) (z l : ℝ) (q : State 2) :
    (raw p x b B z l).val q /8192 = l*signal p x b B z q := by
  dsimp [raw,combining,TubeFunction.centered,signal]
  rw [sum_div,mul_sum]
  apply sum_congr rfl; intro m _
  by_cases hm : frequency m.val = 0
  · simp [coeff,hm,diff_zero _ hm]
  · simp only [coeff,hm,if_false,diff]; ring

def aperture (M : ℝ) := ((32768*M)*exp (frequencyCost 6))⁻¹

theorem aperture_pos {M : ℝ} (hM : 1 ≤ M) : 0 < aperture M := by
  unfold aperture; have := zero_lt_one.trans_le hM; positivity

theorem small_budget {p : ℕ} {R x : ℝ} (A : Budget p R) (hx : |x| ≤ R) (b : Bool) (B : ℕ)
    {z l : ℝ} (hz : |z| ≤ aperture A.M) (hl : |l| ≤ 2) :
    (∑ m : Limited B, |coeff p x b z l m.val| * normCap m.val) ≤ 1 := by
  let E := exp (frequencyCost 6)
  have epos : 0 < E := exp_pos _
  have mpos := zero_lt_one.trans_le A.M_ge
  have h : |z| * E ≤ (32768*A.M)⁻¹ := by
    apply (mul_le_mul_of_nonneg_right hz epos.le).trans_eq
    dsimp [aperture,E]; field_simp
  have h' : |z| * E ≤ 1 := h.trans (inv_le_one_of_one_le₀ (by linarith only [A.M_ge]))
  have each (m : Limited B) : |coeff p x b z l m.val| * normCap m.val ≤ (32768*(|z| * E))*|a p x b m.val| := by
    by_cases hm : frequency m.val=0
    · simp only [coeff,if_pos hm,abs_zero,zero_mul]; positivity
    simp only [coeff,if_neg hm,normCap,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<8192)]
    rw [mul_comm (frequencyCost 6),exp_nat_mul]
    change 8192*|l| *|a p x b m.val| * |z|^(frequency m.val)*(2*E^(frequency m.val)) ≤ _
    have ph : (|z| *E)^(frequency m.val) ≤ |z| *E := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hm
      rw [hj,pow_succ]; exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) h')
    calc
      _ = (16384*|l| *|a p x b m.val|)*(|z| *E)^(frequency m.val) := by rw [mul_pow]; ring
      _ ≤ (16384*2*|a p x b m.val|)*(|z| *E) := by gcongr
      _ = _ := by ring
  apply (sum_le_sum (fun m _ => each m)).trans
  rw [←mul_sum]
  calc
    _ ≤ (32768*(|z| *E))*A.M := mul_le_mul_of_nonneg_left (A.finite_mass hx _ B) (by positivity)
    _ ≤ (32768*((32768*A.M)⁻¹))*A.M := by gcongr
    _ = _ := by field_simp

def normalize {p : ℕ} {R x : ℝ} (A : Budget p R) (hx : |x| ≤ R) (b : Bool) (B : ℕ)
    {z l : ℝ} (hz : |z| ≤ aperture A.M) (hl : |l| ≤ 2) : TubeFunction 2 1 :=
  (raw p x b B z l).widen (small_budget A hx b B hz hl)

theorem normalized_at_rest {p : ℕ} {R x : ℝ} (A : Budget p R) (hx : |x| ≤ R) (b : Bool) (B : ℕ)
    {z l : ℝ} (hz : |z| ≤ aperture A.M) (hl : |l| ≤ 2) : (normalize A hx b B hz hl).val 0=0 := by
  simp [normalize,widen,raw,combining,TubeFunction.centered]

end PredictiveMemory.BPhysical.BandForcing
