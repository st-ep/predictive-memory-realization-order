import PredictiveMemory.BUpperTimeQuadrature

/-! Passing the actual measurable input quotient to the fixed normalized
coarse program in a weighted chronological integral. -/
noncomputable section
open Set MeasureTheory Finset Metric
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

theorem wordMoment_input_ae (u v : RawInput 1) (M : ℝ → ℝ)
    (he : u.val =ᵐ[volume.restrict (Ici (0:ℝ))] v.val)
    (w : List (Fin 3)) (t : ℝ) (ht : 0 ≤ t) : wordMoment u M 0 w t = wordMoment v M 0 w t := by
  induction w generalizing t with
  | nil => rfl
  | cons j w ih =>
    simp only [wordMoment]
    apply intervalIntegral.integral_congr_ae
    rw [Filter.EventuallyEq,ae_restrict_iff' measurableSet_Ici] at he
    filter_upwards [he] with s hs hst
    rw [uIoc_of_le ht] at hst
    rw [hs hst.1.le,ih s hst.1.le]

theorem wordMoment_input_rep (u : RawInput 1) (M : ℝ → ℝ) (w : List (Fin 3)) (t : ℝ) (ht : 0 ≤ t) :
    wordMoment (inputRep (inputOf u)) M 0 w t = wordMoment u M 0 w t :=
  wordMoment_input_ae _ u M (Quotient.mk_out (s:=inputSetoid 1 _) u) w t ht

theorem wordMoment_rescale_source (u : RawInput 1) (M : ℝ → ℝ) (a d : ℝ) (w : List (Fin 3)) (t : ℝ) :
    wordMoment u M a w (d*t+a) = d^w.length * wordMoment (rescaledRaw u a d) (fun s => M (d*s+a)) 0 w t := by
  induction w generalizing t with
  | nil => simp [wordMoment]
  | cons j w ih =>
    let f (s : ℝ) := signedLetter j (u.val s)*wordMoment u M a w s
    have h := intervalIntegral.smul_integral_comp_mul_add (a:=(0:ℝ)) (b:=t) f d a
    rw [mul_zero,zero_add,smul_eq_mul] at h
    change (∫ s in a..(d*t+a), f s) = _
    rw [←h]
    have he (s : ℝ) : f (d*s+a) = d^w.length * (signedLetter j ((rescaledRaw u a d).val s) *
        wordMoment (rescaledRaw u a d) (fun ℓ => M (d*ℓ+a)) 0 w s) := by
      simp only [f,ih,show (rescaledRaw u a d).val s = u.val (d*s+a) from rfl]; ring
    simp only [he,intervalIntegral.integral_const_mul,wordMoment,List.length_cons,pow_succ]
    ring

def coarseInput (u : RawInput 1) (d : ℝ) : Input 1 := inputOf (rescaledRaw u 0 d⁻¹)

/-- A fixed normalized program can be used at duration zero as well. The
coefficient of every nonempty word then vanishes. -/
theorem coarse_word_rescale (u : RawInput 1) (d : ℝ≥0) (M : ℝ → ℝ) (w : List (Fin 3)) :
    wordMoment (inputRep (coarseInput u d)) M 0 w d =
      (d:ℝ)^w.length * wordMoment u (fun s => M (d*s)) 0 w 1 := by
  unfold coarseInput
  apply (wordMoment_input_rep (rescaledRaw u 0 (d:ℝ)⁻¹) M w (d:ℝ) d.2).trans
  rcases eq_or_ne d 0 with rfl|hd
  · cases w <;> simp [wordMoment]
  · have h : 0 < (d:ℝ) := (NNReal.coe_pos).mpr (pos_iff_ne_zero.mpr hd)
    have e : rescaledRaw (rescaledRaw u 0 (d:ℝ)⁻¹) 0 d = u := by
      apply Subtype.ext
      funext s
      change u.val ((d:ℝ)⁻¹*((d:ℝ)*s+0)+0) = u.val s
      simp only [add_zero,←mul_assoc,inv_mul_cancel₀ h.ne',one_mul]
    simpa only [mul_one,add_zero,e] using wordMoment_rescale_source (rescaledRaw u 0 (d:ℝ)⁻¹) M 0 d w 1

theorem scaled_coarse_probe {n : ℕ} (A : PulseBank) (P : Ensemble n 1) (x : Fin P.population → Control n)
    (u : RawInput 1) (d : ℝ≥0) (w : List (Fin 2)) (τ : Observation 1) :
    LipschitzWith (⟨A.mass w*(6400*Real.sqrt n),by positivity [A.mass_nonneg w]⟩*d)
      (fun s : ℝ => A.query w (jointTest P (cellState P x (coarseInput u d) d (d*s))) τ) := by
  have h : LipschitzWith d (fun s : ℝ => (d:ℝ)*s) := LipschitzWith.of_dist_le_mul (fun s t => by
    change |(d:ℝ)*s-(d:ℝ)*t| ≤ (d:ℝ)*|s-t|
    rw [←mul_sub,abs_mul,abs_of_nonneg (NNReal.coe_nonneg d)])
  exact (A.coarse_query_lipschitz P x (coarseInput u d) d w τ).comp h

end PredictiveMemory.Cubic
