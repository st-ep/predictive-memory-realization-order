import PredictiveMemory.BPhysicalFilteredSeries
import PredictiveMemory.BPhysicalReturnModulations
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Centering and realizing the Fourier forcing of the two scalar filters.
The resulting bounded holomorphic law can be used directly in a cascade. -/

noncomputable section
open Real Set MeasureTheory Metric
namespace PredictiveMemory.BPhysical

namespace TubeFunction

private theorem open_model_tube (n : ℕ) : IsOpen (tube n) := by
  have e : tube n = ⋃ x : Control n, ⋂ j : Fin n, {z : Fin n → ℂ | ‖z j-(x.val j:ℂ)‖ < 1/4} := by
    ext z
    simp only [mem_iUnion,mem_iInter,mem_setOf_eq]
    exact ⟨fun ⟨x,hx,h⟩ => ⟨⟨x,hx⟩,h⟩,fun ⟨x,h⟩ => ⟨x.val,x.property,h⟩⟩
  rw [e]
  exact isOpen_iUnion fun x => isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const

/-- A normally convergent series of model-tube functions is again an actual
bounded holomorphic tube function. Local Cauchy bounds also control the
derivatives of the infinite sum. -/
def series {n : ℕ} {B : ℕ → ℝ} (f : (i : ℕ) → TubeFunction n (B i)) (hB : Summable B) :
    TubeFunction n (∑' i, B i) where
  val x := ∑' i, (f i).val x
  ext z := ∑' i, (f i).ext z
  holo := by
    intro z hz
    obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp (open_model_tube n) z hz
    let r := R/2
    have hr : 0 < r := half_pos hR
    have hrR : r < R := half_lt_self hR
    have hsub : ball z r ⊆ tube n := fun x hx => hball ((mem_ball.mp hx).trans hrR)
    have hd (i : ℕ) (x : Fin n → ℂ) (hx : x ∈ ball z r) :
        ‖fderiv ℂ (f i).ext x‖ ≤ 2*B i/r := by
      have hdist : ball x r ⊆ tube n := by
        intro v hv
        apply hball
        change dist v z < R
        exact (dist_triangle v x z).trans_lt (by linarith [mem_ball.mp hv,mem_ball.mp hx,show r=R/2 from rfl])
      apply Complex.norm_fderiv_le_div_of_mapsTo_ball ((f i).holo.mono hdist) _ hr
      intro y hy
      change dist _ _ ≤ _
      rw [dist_eq_norm]
      exact (norm_sub_le ..).trans (by linarith [(f i).bound y (hdist hy),(f i).bound x (hsub hx)])
    exact (hasFDerivAt_tsum_of_isPreconnected
      ((hB.mul_left 2).div_const r) isOpen_ball (convex_ball z r).isPreconnected
      (fun i x hx => ((f i).holo.differentiableAt ((open_model_tube n).mem_nhds (hsub hx))).hasFDerivAt)
      hd (mem_ball_self hr) (hB.of_norm_bounded fun i => (f i).bound z hz)
      (mem_ball_self hr)).differentiableAt.differentiableWithinAt
  bound z hz := by
    have hp := hB.of_nonneg_of_le (fun i => norm_nonneg ((f i).ext z)) (fun i => (f i).bound z hz)
    exact (norm_tsum_le_tsum_norm hp).trans (hp.tsum_mono hB (fun i => (f i).bound z hz))
  real_eq x hx := by simp [Complex.ofReal_tsum,fun i => (f i).real_eq x hx]

/-- Subtraction at rest removes the constant mode, including when the
mask is nonzero at rest. -/
def centered {n : ℕ} {B : ℝ} (f : TubeFunction n B) : TubeFunction n (2*B) where
  val x := f.val x - f.val 0
  ext z := f.ext z - (f.val 0:ℂ)
  holo := f.holo.sub (differentiableOn_const _)
  bound z hz := (norm_sub_le ..).trans (by
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith [f.bound z hz,f.abs_val (zero_mem_cube n)])
  real_eq x hx := by simp [f.real_eq x hx]

def scaled {n : ℕ} {B : ℝ} (f : TubeFunction n B) (c : ℝ) : TubeFunction n (|c| * B) where
  val x := c*f.val x
  ext z := (c:ℂ)*f.ext z
  holo := (differentiableOn_const _).mul f.holo
  bound z hz := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]; gcongr; exact f.bound z hz
  real_eq x hx := by simp [f.real_eq x hx]

end TubeFunction

namespace FilterForcing

/-- One exact normalized law for a continuously driven return filter. The
least nonconstant degree is one, so decreasing the attenuation uniformly
shrinks its forcing even when `χ(0) ≠ 0`. -/
def normalized {B : ℕ → ℝ} (f : (k : ℕ) → TubeFunction 2 (B k)) (c : ℕ → ℝ) (z l : ℝ)
    (hs : Summable fun k => |8192*l*c k*z^k| * (2*B k))
    (hb : (∑' k, |8192*l*c k*z^k| * (2*B k)) ≤ 1) : TubeFunction 2 1 :=
  (TubeFunction.series (fun k => (f k).centered.scaled (8192*l*c k*z^k)) hs).widen hb

theorem rest {B : ℕ → ℝ} (f : (k : ℕ) → TubeFunction 2 (B k)) (c : ℕ → ℝ) (z l : ℝ)
    (hs hb) : (normalized f c z l hs hb).val 0 = 0 := by
  simp [normalized,TubeFunction.series,TubeFunction.widen,TubeFunction.scaled,TubeFunction.centered]

theorem normalized_val {B : ℕ → ℝ} (f : (k : ℕ) → TubeFunction 2 (B k)) (c : ℕ → ℝ) (z l : ℝ)
    (hs hb) (x : State 2) :
    (normalized f c z l hs hb).val x/8192 =
      l * ∑' k, c k*((f k).val x-(f k).val 0)*z^k := by
  dsimp [normalized,TubeFunction.series,TubeFunction.widen,TubeFunction.scaled,TubeFunction.centered]
  rw [← tsum_div_const,← tsum_mul_left]
  exact tsum_congr fun k => by ring

/-- Norms of the unattenuated complex atoms may grow exponentially in their
frequency. A fixed sufficiently small real attenuation controls their
entire tube series. A zero-frequency term is omitted after centering. -/
theorem size {B : ℕ → ℝ} (hB : ∀ k, 0 ≤ B k) (c : ℕ → ℝ) (h0 : c 0 = 0)
    (hc : Summable fun k => |c k|) {z l A H : ℝ}
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hatom : ∀ k, B k ≤ A*H^k)
    (hz : |z| * H ≤ 1) (hbudget : (16384*|l| * A*(|z| * H))*(∑' k, |c k|) ≤ 1) :
    Summable (fun k => |8192*l*c k*z^k| * (2*B k)) ∧
      (∑' k, |8192*l*c k*z^k| * (2*B k)) ≤ 1 := by
  let C := 16384*|l| * A*(|z| * H)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hm (k : ℕ) : |8192*l*c k*z^k| * (2*B k) ≤ C * |c k| := by
    cases k with
    | zero => simp [h0]
    | succ k =>
      simp only [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<8192)]
      calc
        _ ≤ 8192*|l| * |c (k+1)| * |z|^(k+1) * (2*(A*H^(k+1))) := by gcongr; exact hatom _
        _ = (16384*|l| * A*|c (k+1)|) * (|z| * H)^(k+1) := by rw [mul_pow]; ring
        _ ≤ (16384*|l| * A*|c (k+1)|) * (|z| * H) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [pow_succ]
          exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hz)
        _ = _ := by dsimp [C]; ring
  have hs := (hc.mul_left C).of_nonneg_of_le (fun k => mul_nonneg (abs_nonneg _) (by linarith [hB k])) hm
  refine ⟨hs,(hs.tsum_mono (hc.mul_left C) hm).trans ?_⟩
  rwa [tsum_mul_left]

/-- Install both sampled filter forcings and their common physical pole
in a cascade. Each slot's evolution is then evaluated on the same address
history as the cascade registers. -/
def install (C : Cascade) (x : ℝ) (hx : |x| ≤ 1/7)
    (F : Fin 2 → TubeFunction 2 1) (hF : ∀ i, (F i).val 0 = 0) : Cascade :=
  { C with
    rate := ![FilterSampling.realRate x,FilterSampling.realRate x,C.rate 2,C.rate 3,C.rate 4,C.rate 5]
    rate_mem := fun i => by fin_cases i <;> first | exact FilterSampling.rate_mem hx | exact C.rate_mem _
    filter := F
    filter_rest := hF }

theorem installed_coordinate (C : Cascade) (x : ℝ) (hx : |x| ≤ 1/7) (z : ℝ)
    (B : Fin 2 → ℕ → ℝ) (f : (i : Fin 2) → (k : ℕ) → TubeFunction 2 (B i k))
    (c : Fin 2 → ℕ → ℝ)
    (hs : ∀ i, Summable fun k => |8192*FilterSampling.realRate x*c i k*z^k| * (2*B i k))
    (hb : ∀ i, (∑' k, |8192*FilterSampling.realRate x*c i k*z^k| * (2*B i k)) ≤ 1)
    (u : Input 1) {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) :
    let E := install C x hx (fun i => normalized (f i) (c i) z (FilterSampling.realRate x) (hs i) (hb i))
      (fun _ => rest ..)
    (E.trajectory u t (![2,3] i : Fin 8) : ℂ) = FilterSampling.response (FilterSampling.rate x)
      (fun q => ((∑' k, c i k*((f i k).val (addresses u q)-(f i k).val 0)*z^k : ℝ):ℂ)) t := by
  dsimp only
  rw [Cascade.filters_eq _ _ ht,FilterSampling.response_real x _ ht]
  unfold Cascade.filtered
  congr 1
  have hr : (install C x hx (fun i => normalized (f i) (c i) z (FilterSampling.realRate x) (hs i) (hb i))
    (fun _ => rest ..)).rate (i.castLE (by decide)) = FilterSampling.realRate x := by fin_cases i <;> rfl
  rw [hr]
  congr 1
  funext q
  exact normalized_val (f i) (c i) z (FilterSampling.realRate x) (hs i) (hb i) _

end FilterForcing
end PredictiveMemory.BPhysical
