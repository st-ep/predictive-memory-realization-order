import PredictiveMemory.Population
import PredictiveMemory.ExactPredictor
import PredictiveMemory.Statements
import PredictiveMemory.Wave

/-! The absolute peak of the normalized finite bilinear population. For the
lower estimate we compare the from-rest run under constant one with the
stationary solution under that same measurable input. -/

noncomputable section
open Real Set MeasureTheory Filter
open scoped NNReal Topology

namespace PredictiveMemory.Bilinear

theorem population_exact (K : DelayKernel) :
    OnlineFeasible (population K) 0 (K.N * 2) :=
  exact_online_bilinear (population K) K.rate (coupling K)
    (fun _ => field_fst _ _) (fun _ => field_snd _ _) (fun _ _ => rfl)

def rawOne : RawInput 1 := ⟨fun _ => ⟨fun _ => 1, fun _ => by norm_num⟩, measurable_const⟩
def oneInput : Input 1 := inputOf rawOne

private theorem oneInput_ae (t : ℝ) :
    (inputRep oneInput).val =ᵐ[volume.restrict (Icc 0 t)] rawOne.val := by
  have h : (inputRep oneInput).val =ᵐ[volume.restrict (Ici (0 : ℝ))] rawOne.val :=
    Quotient.mk_out (s := inputSetoid 1 _) _
  exact ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self h

def equilibrium (l c : ℝ) : State 2 := ![1/l, c/l]

private theorem equilibrium_solves {l c : ℝ} (hl : 0 < l) :
    Solves (law l c).field oneInput (fun _ => equilibrium l c) := by
  intro T t _
  have hz : (fun s => (law l c).field (equilibrium l c) ((inputRep oneInput).val s))
      =ᵐ[volume.restrict (Icc 0 t)] (fun _ => (0 : State 2)) := by
    filter_upwards [oneInput_ae t] with s hs
    rw [hs]
    ext j
    fin_cases j <;> simp [field_fst, field_snd, equilibrium, rawOne, hl.ne']
    ring
  exact ⟨(show IntegrableOn (fun _ : ℝ => (0 : State 2)) (Icc 0 t) by simp).congr_fun_ae hz.symm, by rw [integral_congr_ae hz]; simp⟩

private theorem equilibrium_mem {l c : ℝ} (hl : 1 ≤ l) (hc : |c| ≤ 1/2) :
    equilibrium l c ∈ cube 2 := by
  have hpos : 0 < l := by linarith
  intro j
  fin_cases j
  · simpa [equilibrium, abs_of_pos hpos] using inv_le_one_of_one_le₀ hl
  · simp [equilibrium, abs_div, abs_of_pos hpos, div_le_one₀ hpos]
    linarith

private theorem coordinate_le_euclideanDist {n : ℕ} (x y : State n) (i : Fin n) :
    |x i - y i| ≤ euclideanDist x y :=
  Real.abs_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (x j - y j)) (Finset.mem_univ i))

theorem constant_one_output_limit (K : DelayKernel) :
    Tendsto (fun d : ℕ => output (population K) oneInput (d : ℝ≥0)) atTop (𝓝 (gain K)) := by
  let P := population K
  let e (i : Fin K.N) := equilibrium (K.rate i) (coupling K i)
  have hl (i : Fin K.N) : 0 < K.rate i := K.rate_pos i
  have hlim (i : Fin K.N) : Tendsto (fun d : ℕ =>
      ((P.unit i).trajectory 0 (zero_mem_cube 2) oneInput (d : ℝ)) 1) atTop (𝓝 (e i 1)) := by
    let U := P.unit i
    let x := U.trajectory 0 (zero_mem_cube 2) oneInput
    have hinit : x 0 = 0 := U.initial .. 
    have hs : Solves U.toUnitLaw.field oneInput (fun _ => e i) := equilibrium_solves (hl i)
    have he : e i ∈ cube 2 := equilibrium_mem (K.rate_mem i).1 (coupling_abs K i)
    have expLim : Tendsto (fun d : ℕ => exp (-(d : ℝ) / 2)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (.atBot_div_const (by norm_num : 0 < (2 : ℝ))
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using expLim.mul_const (euclideanDist (0 : State 2) (e i)))
      (fun _ => dist_nonneg)
    intro d
    have h := U.contracts oneInput x (fun _ => e i) 0 (d : ℝ≥0) (zero_le _)
      (hinit ▸ zero_mem_cube 2) he (U.solves _ _ oneInput _) (hs _)
    simpa [hinit, Real.dist_eq, x] using (coordinate_le_euclideanDist _ _ 1).trans h
  have sumLim := tendsto_finset_sum Finset.univ
    (fun (i : Fin K.N) _ => (hlim i).const_mul (weight K i))
  have hsum : (∑ i, weight K i * e i 1) = gain K := by
    have hmass := (exponentialSum_mass K.coeff K.rate hl).symm.trans K.mass_one
    calc
      _ = ∑ i, gain K * (K.coeff i / K.rate i) := by
        apply Finset.sum_congr rfl
        intro i _
        change weight K i * (coupling K i / K.rate i) = _
        rw [← mul_div_assoc, weight_coupling, mul_div_assoc]
      _ = _ := by rw [← Finset.mul_sum, hmass, mul_one]
  rw [← hsum]
  exact sumLim

theorem isPeak_of_upper (K : DelayKernel)
    (hu : ∀ u t, |output (population K) u t| ≤ gain K) : IsPeak (population K) (gain K) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨u, t, rfl⟩
    exact hu u t
  · intro a ha
    apply le_of_tendsto_of_tendsto (constant_one_output_limit K) tendsto_const_nhds
    exact .of_forall fun d => (le_abs_self _).trans (ha ⟨oneInput, (d : ℝ≥0), rfl⟩)

theorem output_abs_le_gain (K : DelayKernel) (u : Input 1) (t : ℝ≥0) :
    |output (population K) u t| ≤ gain K := by
  rw [output_convolution]
  let w := Wave.ofRaw (inputRep u)
  change |response 1 0 (w.drive K) t| ≤ gain K
  apply response_bound t.coe_nonneg (by simpa using (gain_pos K).le)
    (w.drive_int K 0 t)
  intro s hs
  change |gain K * w.val s * convolve K.eval w.val s| ≤ 1 * gain K
  rw [abs_mul, abs_mul, abs_of_pos (gain_pos K)]
  calc
    _ ≤ gain K * 1 * 1 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (w.bounded s) (gain_pos K).le)
        (w.conv_bound K hs.1) (abs_nonneg _) (by simpa using (gain_pos K).le)
    _ = _ := by ring

theorem population_peak (K : DelayKernel) : IsPeak (population K) (gain K) :=
  isPeak_of_upper K (output_abs_le_gain K)

end PredictiveMemory.Bilinear
