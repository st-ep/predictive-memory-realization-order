import PredictiveMemory.CubicAssembly
import PredictiveMemory.StatePadding
import PredictiveMemory.UpperRate
import PredictiveMemory.Separation

/-! The finite supremum, the uniform simulator obligation, and a qualitative
lower bound on the conditional order obtained from the checked separation. -/

noncomputable section
namespace PredictiveMemory

theorem onlineOrder_le_conditionalSup {n : ℕ} {ε : ℝ} (P : Ensemble n 1)
    (h : staticOrder P (ε/64) ≤ 1) : onlineOrder P ε ≤ conditionalSup n ε :=
  le_sSup ⟨P,h,rfl⟩

theorem conditionalSup_le_of_uniform {n : ℕ} {ε : ℝ} {q : ENat}
    (h : ∀ P : Ensemble n 1, staticOrder P (ε/64) ≤ 1 → onlineOrder P ε ≤ q) :
    conditionalSup n ε ≤ q :=
  sSup_le (by rintro _ ⟨P,hs,rfl⟩; exact h P hs)

/-- The order is finite even before the cubic register budget is known. -/
theorem conditionalSup_finite {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, conditionalSup n ε = (k : ENat) := by
  classical
  obtain ⟨_,δ,_,hδ,_,hu⟩ := Upper.uniform_online_bound hn 1
  let θ := min ε (δ/2)
  have hθ : 0 < θ := lt_min hε (by positivity)
  obtain ⟨q,hq,_⟩ := hu θ hθ ((min_le_right _ _).trans_lt (by linarith))
  have hfinite : conditionalSup n ε ≤ (q : ENat) := by
    apply conditionalSup_le_of_uniform
    intro P _
    apply le_trans _ (hq P)
    change memoryOrder (OnlineFeasible P ε) ≤ memoryOrder (OnlineFeasible P θ)
    apply sInf_le_sInf
    rintro _ ⟨r,hr,rfl⟩
    exact ⟨r, hr.mono (min_le_left _ _), rfl⟩
  exact ⟨_, (ENat.coe_toNat (hfinite.trans_lt (ENat.coe_lt_top q)).ne).symm⟩

/-- An actual predictor for every eligible plant. The threshold is chosen before
the plant. The selected dimension may vary within the common real budget. -/
def CubicRecorderBound : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ η : ℝ, 0 < η →
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ P : Ensemble n 1, staticOrder P (ε/64) ≤ 1 →
        ∃ r : ℕ, OnlineFeasible P ε r ∧ (r : ℝ) ≤ digits ε ^ ((3:ℝ)+η)

theorem cubicUpper_of_recorders (recorders : CubicRecorderBound) : CubicUpper := by
  intro n hn η hη
  obtain ⟨δ,hδ,hδ',hz⟩ := recorders n hn η hη
  refine ⟨δ,hδ,hδ',?_⟩
  intro ε hε hs
  let L := digits ε
  have hL : 0 < L := by
    apply Real.log_pos
    exact (one_lt_div hε).mpr (hs.trans hδ')
  have hB := Real.rpow_nonneg hL.le (3+η)
  have hsup : conditionalSup n ε ≤ (⌊L^(3+η)⌋₊ : ℕ) := by
    apply conditionalSup_le_of_uniform
    intro P hel
    obtain ⟨r,hr,hcost⟩ := hz ε hε hs P hel
    exact (sInf_le ⟨r,hr,rfl⟩ : onlineOrder P ε ≤ (r : ENat)).trans
      (ENat.coe_le_coe.mpr (Nat.le_floor hcost))
  obtain ⟨k,hk⟩ := conditionalSup_finite hn hε
  rw [hk] at hsup
  have hk' : (k : ℝ) ≤ (⌊L^(3+η)⌋₊ : ℕ) := by exact_mod_cast ENat.coe_le_coe.mp hsup
  exact ⟨k,hk,hk'.trans (Nat.floor_le hB)⟩

/-- At each fixed target dimension a single two-state example can be rescaled
to cover every smaller tolerance. Padding preserves its two memory orders. -/
theorem conditionalSup_eventually_ge_nat {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → (d : ENat) ≤ conditionalSup n ε := by
  obtain ⟨P,ρ,hρ,_,hs,r,hr,hd⟩ := twoState_fixedRatio d
  obtain ⟨Q,hQ⟩ := StatePadding.exists_padded hn P
  let δ := ρ/32
  have hδ : 0 < δ := div_pos hρ (by norm_num)
  refine ⟨δ,hδ,?_⟩
  intro ε he hsmall
  let c := ε/δ
  have hc : 0 < c := div_pos he hδ
  have hc₁ : |c| ≤ 1 := (abs_of_pos hc).trans_le ((div_le_one hδ).mpr hsmall.le)
  let R := Q.scaleReadout c hc₁
  have hmap (u t) : output R u t = c * output P u t := by
    rw [show output R u t = _ from output_scaleReadout Q c hc₁ u t,hQ]
  have hscale : c * δ = ε := div_mul_cancel₀ _ hδ.ne'
  have hcut := (orders_of_scaled_output hc hmap (δ/64)).1
  rw [← mul_div_assoc, hscale, show δ/64 = ρ/2048 by dsimp [δ]; ring,hs] at hcut
  have hon := (orders_of_scaled_output hc hmap δ).2
  rw [hscale,hr] at hon
  exact (ENat.coe_le_coe.mpr hd).trans
    (hon ▸ onlineOrder_le_conditionalSup R hcut.le)

end PredictiveMemory
