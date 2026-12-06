import PredictiveMemory.Contraction
import PredictiveMemory.Kernel

noncomputable section
open Real Set MeasureTheory Filter
open scoped NNReal

namespace PredictiveMemory.Bilinear

def budget (K : DelayKernel) : ℝ := ∑ i, |K.coeff i|
def gain (K : DelayKernel) : ℝ := (1 + 2 * budget K)⁻¹
def weight (K : DelayKernel) (i : Fin K.N) : ℝ := |K.coeff i| / budget K
def coupling (K : DelayKernel) (i : Fin K.N) : ℝ := gain K * budget K * SignType.sign (K.coeff i)

theorem budget_pos (K : DelayKernel) : 0 < budget K := by
  have hN : 0 < K.N := by
    by_contra! h
    have h' : K.N = 0 := by omega
    have he : ∀ t, exponentialSum K.coeff K.rate t = 0 := by
      intro t
      haveI : IsEmpty (Fin K.N) := by rw [h']; infer_instance
      simp [exponentialSum]
    simpa [he] using K.mass_one
  exact Finset.sum_pos' (fun i _ => abs_nonneg _) ⟨⟨0, hN⟩, Finset.mem_univ _, abs_pos.mpr (K.coeff_ne _)⟩

theorem gain_pos (K : DelayKernel) : 0 < gain K := by
  unfold gain; positivity [budget_pos K]

theorem gain_le_one (K : DelayKernel) : gain K ≤ 1 := by
  unfold gain; apply inv_le_one_of_one_le₀; linarith [budget_pos K]

theorem coupling_abs (K : DelayKernel) (i : Fin K.N) : |coupling K i| ≤ 1/2 := by
  have h := K.coeff_ne i
  have hd : 0 < 1 + 2 * budget K := by linarith [budget_pos K]
  have hsg : |(SignType.sign (K.coeff i) : ℝ)| = 1 := by
    rcases h.lt_or_gt with hi | hi <;> simp [sign_neg, sign_pos, hi]
  rw [coupling, abs_mul, hsg, mul_one, abs_of_pos (mul_pos (gain_pos K) (budget_pos K))]
  unfold gain
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ hd).mpr; linarith

theorem weight_coupling (K : DelayKernel) (i : Fin K.N) :
    weight K i * coupling K i = gain K * K.coeff i := by
  have hb := (budget_pos K).ne'
  unfold weight coupling
  rcases (K.coeff_ne i).lt_or_gt with hi | hi <;>
    simp [abs_of_neg, abs_of_pos, sign_neg, sign_pos, hi] <;> field_simp

def population (K : DelayKernel) : Ensemble 2 1 where
  population := K.N
  weight := weight K
  weight_pos i := div_pos (abs_pos.mpr (K.coeff_ne i)) (budget_pos K)
  weight_sum := by simp only [weight, ← Finset.sum_div]; exact div_self (budget_pos K).ne'
  unit i := normalizedUnit (K.rate i) (coupling K i) (K.rate_mem i).1 (K.rate_mem i).2 (coupling_abs K i)

/-- Exact aggregate trajectory, from rest, for a common measurable physical input. -/
theorem output_convolution (K : DelayKernel) (u : Input 1) (t : ℝ≥0) :
    output (population K) u t =
      response 1 0 (fun s => gain K * signal u s * convolve K.eval (signal u) s) t := by
  change (∑ i, weight K i * response 1 0
    (fun s => coupling K i * signal u s * response (K.rate i) 0 (signal u) s) t) = _
  have hresp (f : ℝ → ℝ) : response 1 0 f t = ∫ s in 0..(t:ℝ), exp (-1 * (t-s)) * f s := by
    rw [response_duhamel]; ring
  simp only [hresp]
  simp_rw [← intervalIntegral.integral_const_mul]
  have hi (i : Fin K.N) : IntervalIntegrable (fun s =>
      weight K i * (exp (-1 * ((t:ℝ)-s)) *
        (coupling K i * signal u s * response (K.rate i) 0 (signal u) s))) volume 0 t :=
    ((forcing_int (K.rate i) (coupling K i) 0 u t).continuousOn_mul (by fun_prop)).const_mul _
  rw [← intervalIntegral.integral_finset_sum (fun i _ => hi i)]
  apply intervalIntegral.integral_congr
  intro s _
  have h := aggregate_convolution K.rate K.coeff (weight K) (coupling K) (gain K) s (signal u)
    (signal_int u 0 s) (weight_coupling K)
  calc
    _ = (exp (-1 * ((t:ℝ)-s)) * signal u s) *
        ∑ i, weight K i * coupling K i * response (K.rate i) 0 (signal u) s := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    _ = _ := by rw [h]; unfold DelayKernel.eval exponentialSum; ring

end PredictiveMemory.Bilinear
