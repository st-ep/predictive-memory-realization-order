import PredictiveMemory.BPhysicalFourierTensor

/-! A single stretched-exponential coefficient budget on the square, uniform
over every function with the same bounds on its pure coordinate derivatives. -/
noncomputable section
open Set Real
namespace PredictiveMemory.BPhysical.Gevrey

structure Jets (f : ℝ → ℝ) (A B σ : ℝ) : Prop where
  smooth : ContDiff ℝ (↑(⊤:ℕ∞) : WithTop ℕ∞) f
  seam : ∀ n, iteratedDeriv n f 1 = iteratedDeriv n f 0
  size : ∀ n, ∀ x ∈ Icc (0:ℝ) 1, ‖iteratedDeriv n f x‖ ≤ A*B^n*(n.factorial:ℝ)^σ

structure SquareJets (f : ℝ → ℝ → ℝ) (A B σ : ℝ) : Prop where
  continuous : Continuous f.uncurry
  first : ∀ y ∈ Icc (0:ℝ) 1, Jets (fun x => f x y) A B σ
  second : ∀ x ∈ Icc (0:ℝ) 1, Jets (f x) A B σ
  seam_first : ∀ y, f 0 y = f 1 y
  seam_second : ∀ x, f x 0 = f x 1

def totalFreq (k : ℤ×ℤ) : ℕ := k.1.natAbs+k.2.natAbs

private theorem cast_freq (k : ℤ×ℤ) : (totalFreq k:ℝ) = |(k.1:ℝ)|+|(k.2:ℝ)| := by
  simp only [totalFreq,Nat.cast_add,Nat.cast_natAbs,Int.cast_abs]

def spectrum (f : ℝ → ℝ → ℝ) := doubleCoeff (fun x y => (f x y:ℂ))

private theorem single_decay {f : ℝ → ℝ} {A B σ : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hσ : 0 < σ) (h : Jets f A B σ) (i : ℤ) :
    ‖complexCoeff (fun t => (f t:ℂ)) i‖ ≤ 2*A*exp (-(log 2/(2*B)^(σ⁻¹))*|(i:ℝ)|^(σ⁻¹)) := by
  rw [complexCoeff_eq]
  apply (fourier_decay h.smooth h.seam hA hB hσ h.size i).trans_eq
  rw [div_rpow (abs_nonneg _) (by positivity)]
  congr 2
  ring

theorem spectrum_budget {A B σ : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hσ : 1 ≤ σ) :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℝ, ∀ f : ℝ → ℝ → ℝ, SquareJets f A B σ →
      Summable (fun k : ℤ×ℤ => ‖spectrum f k‖*exp (c*(totalFreq k:ℝ)^(σ⁻¹))) ∧
      (∑' k, ‖spectrum f k‖*exp (c*(totalFreq k:ℝ)^(σ⁻¹))) ≤ M ∧
      ∀ x ∈ Ioc (0:ℝ) 1, ∀ y ∈ Ioc (0:ℝ) 1,
        HasSum (fun k : ℤ×ℤ => spectrum f k*wave k.1 x*wave k.2 y) (f x y:ℂ) := by
  let t := log 2/(2*B)^(σ⁻¹)
  let c := t/4
  have ht : 0 < t := div_pos (log_pos (by norm_num)) (by positivity)
  have hc : 0 < c := by dsimp [c]; positivity
  have hβ : 0 < σ⁻¹ := inv_pos.mpr (by linarith)
  have hb : σ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hσ
  let w := fun i : ℤ => exp (-c*|(i:ℝ)|^(σ⁻¹))
  let maj := fun k : ℤ×ℤ => 2*A*(w k.1*w k.2)
  have sw : Summable w := stretched_summable hc hβ
  have sm : Summable maj := (sw.mul_of_nonneg sw (fun k => (exp_pos _).le) (fun k => (exp_pos _).le)).mul_left (2*A)
  refine ⟨c,hc,∑' k, maj k,?_⟩
  intro f hf
  let F := fun x y => (f x y:ℂ)
  have hF : Continuous F.uncurry := Complex.continuous_ofReal.comp hf.continuous
  have axis₂ (k : ℤ×ℤ) : ‖spectrum f k‖ ≤ 2*A*exp (-t*|(k.2:ℝ)|^(σ⁻¹)) := by
    apply norm_complexCoeff
    intro x hx; exact single_decay hA hB (by linarith) (hf.second x hx) k.2
  have axis₁ (k : ℤ×ℤ) : ‖spectrum f k‖ ≤ 2*A*exp (-t*|(k.1:ℝ)|^(σ⁻¹)) := by
    unfold spectrum; rw [coeff_swap hF k]
    apply norm_complexCoeff
    intro y hy; exact single_decay hA hB (by linarith) (hf.first y hy) k.1
  have bound (k : ℤ×ℤ) : ‖spectrum f k‖*exp (c*(totalFreq k:ℝ)^(σ⁻¹)) ≤ maj k := by
    let v := |(k.1:ℝ)|^(σ⁻¹)
    let z := |(k.2:ℝ)|^(σ⁻¹)
    have hfr : (totalFreq k:ℝ)^(σ⁻¹) ≤ v+z := by
      rw [cast_freq]; exact Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hβ.le hb
    have hsum : ‖spectrum f k‖ ≤ 2*A*exp (-t*max v z) := by
      rcases le_total v z with h|h
      · rw [max_eq_right h]; exact axis₂ k
      · rw [max_eq_left h]; exact axis₁ k
    apply (mul_le_mul_of_nonneg_right hsum (exp_pos _).le).trans
    dsimp only [maj,w]
    rw [mul_assoc,←exp_add,←exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    change -t*max v z+c*(totalFreq k:ℝ)^(σ⁻¹) ≤ -c*v + -c*z
    dsimp only [c]
    nlinarith [mul_le_mul_of_nonneg_left hfr ht.le,
      mul_le_mul_of_nonneg_left (le_max_left v z) ht.le,mul_le_mul_of_nonneg_left (le_max_right v z) ht.le]
  have hsum := sm.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg (spectrum f k)) (exp_pos _).le) bound
  refine ⟨hsum,hsum.tsum_le_tsum bound sm,?_⟩
  intro x hx y hy
  apply reconstruct_square hF (fun y => congrArg Complex.ofReal (hf.seam_first y))
    (fun x => congrArg Complex.ofReal (hf.seam_second x)) _ _ hx hy
  · intro q hq
    apply ((stretched_summable ht hβ).mul_left (2*A)).of_norm_bounded
    exact fun j => single_decay hA hB (by linarith) (hf.second q (Ioc_subset_Icc_self hq)) j
  · exact hsum.of_nonneg_of_le (fun k => norm_nonneg _) (fun k =>
      le_mul_of_one_le_right (norm_nonneg _) (one_le_exp (mul_nonneg hc.le (rpow_nonneg (Nat.cast_nonneg _) _))))

end PredictiveMemory.BPhysical.Gevrey
