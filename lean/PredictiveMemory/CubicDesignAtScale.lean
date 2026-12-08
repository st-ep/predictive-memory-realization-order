import PredictiveMemory.CubicBellScales
import PredictiveMemory.CubicHandoffBudget
import PredictiveMemory.BExperimentBankOrders
import PredictiveMemory.BExperimentDelay
import PredictiveMemory.BExperimentSpan

/-! A single concrete score design at every sufficiently large integer
scale. The same bell, time kernels and packed sites are used throughout. -/
noncomputable section
open Set MeasureTheory Real Filter
open scoped NNReal Topology
namespace PredictiveMemory.CubicExperiment.Packing

def delayUnit : ℝ := 256*log (3/2)
def delayPrice : ℝ := 128*log (27/4)
def cutUnit : ℝ := 4*(delayPrice+1)
def bankRate (R N : ℕ) : ℝ := 1/(16*R*delayCenter N)
def smoothingDegree (accuracy : ℝ) (R N : ℕ) : ℕ :=
  ⌈16/bankRate R N*(|accuracy|+1)*log (((N:ℝ)+2)/bankRate R N)⌉₊

theorem delayUnit_pos : 0 < delayUnit := by unfold delayUnit; positivity [log_pos (by norm_num : (1:ℝ)<3/2)]
theorem cutUnit_pos : 0 < cutUnit := by unfold cutUnit delayPrice; positivity [log_pos (by norm_num : (1:ℝ)<27/4)]
theorem bankRate_pos {R N : ℕ} (hR : 0 < R) (hN : 0 < N) : 0 < bankRate R N := by
  unfold bankRate
  rw [delayCenter_eq]; change 0 < 1/(16*(R:ℝ)*(delayUnit*(N:ℝ)))
  positivity [delayUnit_pos]

def designAt {a : ℝ} (s : Scales a) (rootLo root c accuracy : ℝ) (R N : ℕ) (hN : 1 < (N:ℝ))
    (hS : 0 < count root (margin N) (width s N) s.k) : ScoreDesign s.k (count root (margin N) (width s N) s.k) :=
  design rootLo root (margin N) (width s N) (fun j => rpow_pos_of_pos (by linarith) _) s.k s.depth_pos
    hS (pow_pos (log_pos hN) _)
    (SpatialBell.value c s.β₀ (N^3)) (spanKernel N ((N:ℝ)^(s.γ-1))) (delay N)
    (smoothing (bankRate R N) (smoothingDegree accuracy R N))
    (SpatialBell.continuous_value ..) (spanKernel_continuous ..) (delay_continuous _) (smoothing_continuous ..)

theorem rate_eventually {R : ℕ} (hR : 0 < R) :
    ∀ᶠ N : ℕ in atTop, 0 < bankRate R N ∧ bankRate R N ≤ 1 ∧ 1 ≤ delayCenter N := by
  have h := (tendsto_natCast_atTop_atTop.const_mul_atTop delayUnit_pos).eventually_ge_atTop 1
  filter_upwards [h,eventually_ge_atTop 1] with N hN hn
  have hd : 1 ≤ delayCenter N := (delayCenter_eq N).symm ▸ hN
  refine ⟨bankRate_pos hR hn, ?_, hd⟩
  rw [bankRate,div_le_one (by positivity [show 0 < delayCenter N by linarith])]
  have hr : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  nlinarith only [mul_le_mul_of_nonneg_right (by linarith : (1:ℝ) ≤ 16*R) (show 0 ≤ delayCenter N by linarith),hd]

theorem smoothing_degree_lower (accuracy : ℝ) {R N : ℕ} (ha : 0 < bankRate R N) (ha' : bankRate R N ≤ 1) :
    0 < smoothingDegree accuracy R N ∧
      log (1/bankRate R N) ≤ bankRate R N * (smoothingDegree accuracy R N:ℝ)/16 ∧
      1/(4*bankRate R N) ≤ (smoothingDegree accuracy R N:ℝ)/8 := by
  let a := bankRate R N
  have nn : 2 ≤ ((N:ℝ)+2)/a := (le_div_iff₀ ha).mpr (by linarith only [ha',(Nat.cast_nonneg N : 0 ≤ (N:ℝ))])
  have hl : log 2 ≤ log (((N:ℝ)+2)/a) := log_le_log (by norm_num) nn
  have ln : 1/2 ≤ log (((N:ℝ)+2)/a) := (by linarith only [log_two_gt_d9] : (1:ℝ)/2 ≤ log 2).trans hl
  have la : log (1/a) ≤ log (((N:ℝ)+2)/a) := log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith only [(Nat.cast_nonneg N : 0 ≤ (N:ℝ))] : (1:ℝ) ≤ N+2) ha.le)
  have lp : 0 < log (((N:ℝ)+2)/a) := by linarith
  let d := smoothingDegree accuracy R N
  have lb : 16/a*(|accuracy|+1)*log (((N:ℝ)+2)/a) ≤ (d:ℝ) := Nat.le_ceil _
  have pos : 0 < d := Nat.one_le_ceil_iff.mpr (mul_pos (mul_pos (by positivity) (by positivity)) lp)
  have dd : 16/a*log (((N:ℝ)+2)/a) ≤ d := (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg accuracy])) lp.le).trans lb
  have eqn : (16/a*log (((N:ℝ)+2)/a))*a = 16*log (((N:ℝ)+2)/a) := by field_simp [show a ≠ 0 from ha.ne']
  have bound := mul_le_mul_of_nonneg_right dd ha.le
  rw [eqn] at bound
  refine ⟨pos,la.trans (by linarith only [bound]),?_⟩
  apply (div_le_iff₀ (by positivity : 0 < 4*a)).mpr
  nlinarith only [bound,ln]

theorem degree_cost (accuracy : ℝ) {R : ℕ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, (smoothingDegree accuracy R N:ℝ) ≤ C*N*log N := by
  let g := 16*(R:ℝ)*delayUnit
  have gp : 0 < g := by dsimp only [g]; positivity [delayUnit_pos]
  let C := 16*g*(|accuracy|+1)*3+1
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  have grow := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [eventually_ge_atTop ⌈2*g⌉₊,eventually_ge_atTop 2,grow,rate_eventually hR] with N nb hn lg hr
  have np : (2:ℝ) ≤ N := by exact_mod_cast hn
  have hp : 0 < (N:ℝ) := by linarith
  have gn : 2*g ≤ N := (Nat.le_ceil _).trans (Nat.cast_le.mpr nb)
  have idrate : bankRate R N = 1/(g*N) := by unfold bankRate g; rw [delayCenter_eq]; unfold delayUnit; ring
  have up : ((N:ℝ)+2)*(g*N) ≤ (N:ℝ)^3 := by
    calc _ ≤ (2*N)*(g*N) := mul_le_mul_of_nonneg_right (by linarith only [np]) (mul_nonneg gp.le hp.le)
         _ ≤ _ := (mul_le_mul_of_nonneg_right gn (sq_nonneg (N:ℝ))).trans_eq' (by ring) |>.trans_eq (by ring)
  have ln : log (((N:ℝ)+2)*(g*N)) ≤ 3*log (N:ℝ) := by
    simpa only [log_pow] using log_le_log (by positivity) up
  have lod : 0 ≤ log (((N:ℝ)+2)*(g*N)) := by
    apply log_nonneg
    have gr := hr.2.1
    rw [idrate,div_le_one (mul_pos gp hp)] at gr
    exact one_le_mul_of_one_le_of_one_le (by linarith) gr
  unfold smoothingDegree
  rw [idrate]
  simp only [one_div,div_inv_eq_mul]
  have ce := (Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (by positivity : 0 ≤ (16:ℝ)*(g*N)) (by positivity : 0 ≤ |accuracy|+1)) lod)).le
  have hln := mul_le_mul_of_nonneg_left ln (by positivity : 0 ≤ 16*(g*N)*(|accuracy|+1))
  dsimp only [C]
  nlinarith only [ce,hln,one_le_mul_of_one_le_of_one_le (show (1:ℝ) ≤ N by linarith) (show 1 ≤ log (N:ℝ) from lg)]

end PredictiveMemory.CubicExperiment.Packing
