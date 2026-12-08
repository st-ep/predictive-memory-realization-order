import PredictiveMemory.CubicScoreMass

/-! The spatial width product and constants in the short-window rate
bound. The factor S is the leaf count; both arms contribute the same U. -/
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal BigOperators
namespace PredictiveMemory.CubicExperiment.ScoreDesign
variable {k S : ℕ}

def widthMass (D : ScoreDesign k S) := D.width k * ∏ j : Fin k, (D.width j)^2

theorem width_product (w : ℕ → ℝ) (n : ℕ) :
    (∏ i : Fin (2*n+1), w (i.val/2)) = w n * ∏ j : Fin n, (w j)^2 := by
  have aux (r : ℕ) : ∏ i ∈ Finset.range (2*r+1), w (i/2) =
      w r * ∏ j ∈ Finset.range r, (w j)^2 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show 2*(r+1)+1=(2*r+1)+1+1 by omega,Finset.prod_range_succ,Finset.prod_range_succ,ih,
        Finset.prod_range_succ,show (2*r+1+1)/2 = r+1 by omega,show (2*r+1)/2=r by omega]
      ring
  simpa only [Finset.prod_range] using aux n

def widthConstant (k : ℕ) (c τ B : ℝ) :=
  10*2^(2*k+1)*exp τ * ((B/c+1)/(1-exp (-(1/((2*k+1:ℕ):ℝ))*τ)))^(2*k+1)

theorem armBudget_le_widthMass (D : ScoreDesign k S) {c τ tail B : ℝ}
    (hc : 0 < c) (hτ : 0 < τ) (htail : 0 ≤ tail) (hB : ∀ z, 0 ≤ D.bell z)
    (hM : ∫ z, D.bell z ≤ B) (hsmall : ∀ j ≤ k, τ*tail ≤ D.width j) :
    D.armBudget c τ tail ≤ widthConstant k c τ B * D.widthMass := by
  let d := 1-exp (-(1/((2*k+1:ℕ):ℝ))*τ)
  have dp : 0 < d := sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hτ))
  have ib : 0 ≤ ∫ z, D.bell z := integral_nonneg hB
  have fpos (i : Fin (2*k+1)) : 0 ≤ D.widthBudget i c τ tail/d := div_nonneg
    (add_nonneg (mul_nonneg (div_nonneg (D.width_pos _ (level_le i)).le hc.le) ib) (mul_nonneg hτ.le htail)) dp.le
  have leq (i : Fin (2*k+1)) : D.widthBudget i c τ tail/d ≤ ((B/c+1)/d)*D.width (i.val/2) := by
    have h := add_le_add
      (mul_le_mul_of_nonneg_left hM (div_nonneg (D.width_pos _ (level_le i)).le hc.le)) (hsmall _ (level_le i))
    calc _ ≤ (D.width (i.val/2)/c*B+D.width (i.val/2))/d := div_le_div_of_nonneg_right h dp.le
         _ = _ := by ring
  apply (mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun i _ => fpos i) (fun i _ => leq i)) (by positivity : 0 ≤ (10:ℝ)*2^(2*k+1)*exp τ)).trans_eq
  unfold widthMass widthConstant
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,width_product,d]
  ring

/-- The actual combined write/read mass in every terminal strip, with the
uniform constant independent of delay H, observation time and leaf. -/
theorem leaf_window_size (D : ScoreDesign k S) (u : Input 1) (l : Fin S)
    {c band tail τ H K B : ℝ} (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1)
    (hI : Integrable D.bell) (hc : 0 < c) (htail : 0 ≤ tail) (hτ : 0 < τ)
    (hw : c ≤ 2*(4/100-band-2*τ)) (hv : ∀ z lane : ℝ, lane ∈ ({4/100,5/100}:Set ℝ) →
       band < |z-lane| → D.bell ((z-lane)/D.velocityWidth) ≤ tail)
    (hspan : ∀ t : ℝ, 0 ≤ t → |D.span t| ≤ exp (-t))
    (hK : 0 ≤ K) (hd : ∀ q : ℝ, 0 ≤ q → |D.delay q| ≤ K*(1/(1+|q-H|)^4))
    (hM : ∫ z, D.bell z ≤ B) (hsmall : ∀ j ≤ k, τ*tail ≤ D.width j) (b : ℝ) :
    (∫⁻ x in (fun x : Times k => atLabel x.2 (2*k)) ⁻¹' Icc (b-τ) b,D.pairDensity u l x) ≤
      ENNReal.ofReal K*ENNReal.ofReal (delayWindowCost τ)*
        (ENNReal.ofReal (widthConstant k c τ B * D.widthMass))^2 := by
  have hA := ENNReal.ofReal_le_ofReal (D.armBudget_le_widthMass hc hτ htail (fun z => (hB z).1) hM hsmall)
  have m (lane : ℝ) (hl : lane ∈ ({4/100,5/100}:Set ℝ)) (hh : c ≤ 2*(lane-band-2*τ)) (b : ℝ) :=
    (D.armDensity_window u l hB hI hc htail hτ hh (fun z => hv z lane hl) hspan b).trans hA
  have h := D.pairDensity_window u l hτ hK hd
    (m (4/100) (by simp) hw) (m (5/100) (by simp) (by linarith)) b
  simpa only [sq,mul_assoc] using h

end PredictiveMemory.CubicExperiment.ScoreDesign
