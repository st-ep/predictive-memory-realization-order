import PredictiveMemory.BUpperCoarseNormalization

/-! One positive coarse program lookup for the entire closed cell, with small
prescribed errors for each accumulated word and tolerances uniform in inputs. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

/-- At arbitrary partial duration h, each program with positive lookup weight
matches every true nonconstant word through the chosen degree. Short cells
need no accurate inversion of the duration powers. -/
theorem partial_coarse_programs (q : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ e : ℝ, 0 < e ∧ ∃ (N : ℕ) (program : Fin N → RawInput 1) (weight : ℝ × State (4^q) → State N),
    LocallyLipschitz weight ∧ (∀ y i, 0 ≤ weight y i) ∧ (∀ y, ∑ i, weight y i = 1) ∧
    ∀ (u : RawInput 1) (a h : ℝ), h ∈ Icc (0:ℝ) 1 → ∀ z : State (4^q),
      (∀ k : WordAddress q, k.val ≠ 0 → |z k-wordMoment u (fun _ => 1) a (decodeAddress q k.val) (h+a)| ≤ e) →
      ∀ i, 0 < weight (h,z) i → ∀ w : List (Fin 3), 0 < w.length → w.length ≤ q →
        |h^w.length * wordMoment (program i) (fun _ => 1) 0 w 1 - wordMoment u (fun _ => 1) a w (h+a)| ≤ τ := by
  let a₀ := min (1/2) (τ/4)
  have ha₀ : 0 < a₀ := lt_min (by norm_num) (by positivity)
  have h₀ : a₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let ν := τ/18
  have hν : 0 < ν := by dsimp [ν]; positivity
  obtain ⟨κ,hκ,e,he,hnorm⟩ := normalizeCoarse_accuracy q ha₀ h₀ hν
  obtain ⟨N,prog,wgt,hreg,hn,hprob,hacc⟩ := coarse_program_lookup q hν
  let normalize (p : ℝ × State (4^q)) := normalizeCoarse q κ p.1 p.2
  refine ⟨e,he,N,prog,wgt ∘ normalize,hreg.comp (normalizeCoarse_regular q hκ),fun p => hn _,fun p => hprob _,?_⟩
  intro u a h hh z hz i hi w hw hq
  let U := rescaledRaw u a h
  have es := wordMoment_rescale u a h w 1
  simp only [mul_one] at es
  rw [es,←mul_sub,abs_mul,abs_of_nonneg (pow_nonneg hh.1 _)]
  by_cases hbig : a₀ ≤ h
  · have H := hacc U (normalize (h,z)) (hnorm u a h hbig z hz) i hi w hq
    apply (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hh.1 hh.2)).trans
    exact H.trans (by dsimp [ν]; linarith)
  · have hm (p : RawInput 1) : |wordMoment p (fun _ => 1) 0 w 1| ≤ 1 :=
      (wordMoment_bound p (a:=0) (h:=1) zero_le_one (by simp) w 1 (by simp)).trans_eq (one_pow _)
    have hpow : h^w.length ≤ h := by simpa only [pow_one] using pow_le_pow_of_le_one hh.1 hh.2 hw
    have hdiff := (abs_sub _ _).trans (add_le_add (hm (prog i)) (hm U))
    apply (mul_le_mul hpow hdiff (abs_nonneg _) hh.1).trans
    linarith only [lt_of_not_ge hbig,min_le_right (1/2:ℝ) (τ/4),show a₀=min (1/2) (τ/4) from rfl,hτ]

end PredictiveMemory.Cubic
