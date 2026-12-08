import PredictiveMemory.BPhysicalTransfer
import PredictiveMemory.BPhysicalMass
import PredictiveMemory.BPhysicalQuadrature
import PredictiveMemory.BPhysicalProducts
import PredictiveMemory.BPhysicalAddress
import PredictiveMemory.BPhysicalDisplacements
import PredictiveMemory.ReadoutScaling

/-! The positive ensemble in Proposition `cub:physical`. Surplus positive mass
is spread equally over the finite summands. Attenuating the signed readout by
the corresponding factor keeps the divisor independent of their number.
A zero coefficient gives a silent unit with strictly positive weight. -/

noncomputable section
open scoped NNReal BigOperators

namespace PredictiveMemory.BPhysical

def coefficientMass {k : ℕ} (c : Fin (k+1) → ℝ) : ℝ := ∑ i, |c i|

private theorem mass_nonneg {k : ℕ} (c : Fin (k+1) → ℝ) : 0 ≤ coefficientMass c :=
  Finset.sum_nonneg (fun i _ => abs_nonneg (c i))

private def share (k : ℕ) : ℝ := ((k+1 : ℕ) : ℝ)⁻¹

private theorem share_pos (k : ℕ) : 0 < share k := by unfold share; positivity

private def amplitude {k : ℕ} (c : Fin (k+1) → ℝ) (i : Fin (k+1)) : ℝ :=
  |c i| + share k

private theorem amplitude_pos {k : ℕ} (c : Fin (k+1) → ℝ) (i : Fin (k+1)) :
    0 < amplitude c i := add_pos_of_nonneg_of_pos (abs_nonneg _) (share_pos _)

private theorem abs_ratio_le {k : ℕ} (c : Fin (k+1) → ℝ) (i : Fin (k+1)) :
    |c i / amplitude c i| ≤ 1 := by
  rw [abs_div, abs_of_pos (amplitude_pos c i), div_le_one (amplitude_pos c i)]
  exact le_add_of_nonneg_right (share_pos _).le

/-- A signed sum of eight-state responses, as a positive physical mean.
The surplus unit mass keeps all weights positive, even for zero coefficients. -/
def population {k : ℕ} (c : Fin (k+1) → ℝ)
    (U : Fin (k+1) → NormalizedUnit 8 1) : Ensemble 8 1 where
  population := k+1
  unit i := (U i).scaleReadout (c i / amplitude c i) (abs_ratio_le c i)
  weight i := amplitude c i / (1 + coefficientMass c)
  weight_pos i := div_pos (amplitude_pos c i) (by linarith [mass_nonneg c])
  weight_sum := by
    rw [← Finset.sum_div, div_eq_one_iff_eq (by linarith [mass_nonneg c])]
    simp [amplitude, share, coefficientMass, Finset.sum_add_distrib, add_comm]
    exact mul_inv_cancel₀ (by positivity)

def divisor {k : ℕ} (c : Fin (k+1) → ℝ) (σ : ℝ) : ℝ :=
  (1 + coefficientMass c) / σ^4

theorem one_le_divisor {k : ℕ} (c : Fin (k+1) → ℝ) {σ : ℝ}
    (hσ : 0 < σ) (hσ' : σ ≤ 1) : 1 ≤ divisor c σ := by
  apply (one_le_div (pow_pos hσ 4)).mpr
  exact (pow_le_one₀ hσ.le hσ').trans (by linarith [mass_nonneg c])

/-- Four ordered insertions cost four powers of the same physical coupling. -/
theorem divisor_mul_output {k : ℕ} (c : Fin (k+1) → ℝ) (U : Fin (k+1) → NormalizedUnit 8 1)
    {σ : ℝ} (hσ : 0 < σ) (u : Input 1) (t : ℝ≥0) :
    divisor c σ * output (population c U) u t =
      ∑ i, c i * ((U i).readout ((U i).trajectory 0 (zero_mem_cube 8) u t) / σ^4) := by
  unfold output
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ((1 + coefficientMass c) / σ^4) * ((amplitude c i / (1 + coefficientMass c)) *
    ((c i / amplitude c i) * (U i).readout ((U i).trajectory 0 (zero_mem_cube 8) u t))) = _
  have hm : 0 < 1 + coefficientMass c := by linarith [mass_nonneg c]
  field_simp [hm.ne', (amplitude_pos c i).ne', hσ.ne']

/-- The coefficient bound and the four small couplings exhaust the
normalization cost, including a family containing arbitrarily many terms. -/
theorem log_divisor {k : ℕ} (c : Fin (k+1) → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Real.log (divisor c σ) = Real.log (1 + coefficientMass c) - 4 * Real.log σ := by
  have hm : 0 < 1 + coefficientMass c := by linarith [mass_nonneg c]
  rw [divisor, Real.log_div hm.ne' (pow_ne_zero _ hσ.ne'), Real.log_pow]
  norm_num

/-- The pre-normalization approximation is evaluated on the actual
trajectories of each member of a single, fixed population. -/
theorem approximates_of_register_sum {k : ℕ} (c : Fin (k+1) → ℝ)
    (U : Fin (k+1) → NormalizedUnit 8 1) {σ δ : ℝ} (hσ : 0 < σ)
    (Y : Input 1 → ℝ≥0 → ℝ)
    (hsum : ∀ u (t : ℝ≥0),
      |(∑ i, c i * ((U i).readout ((U i).trajectory 0 (zero_mem_cube 8) u t) / σ^4))
        - Y u t| ≤ δ) :
    Approximates (population c U) Y (divisor c σ) δ := by
  intro u t
  rw [divisor_mul_output c U hσ]
  exact hsum u t

/-- Finite approximation of a specified score by the four-integral summands
of Appendix I, before taking a physical mean. The scalar cost bounds both
the total coefficient mass and the four rescalings. All witnesses precede
the input and observation time. -/
def HasRegisterExpansion (Y : Input 1 → ℝ≥0 → ℝ) (δ cost : ℝ) : Prop :=
  ∃ (k : ℕ) (c : Fin (k+1) → ℝ) (C : Fin (k+1) → Cascade) (σ : ℝ),
    0 < σ ∧ σ ≤ 1 ∧ Real.log (1+coefficientMass c) - 4*Real.log σ ≤ cost ∧
    ∀ u (t : ℝ≥0), |(∑ i, c i *
      ((C i).term u t / σ^4)) - Y u t| ≤ δ

/-- Construct a fixed eight-state population from the finite expansion and
its estimates. The cost and the absolute error pass to the actual observation. -/
theorem HasRegisterExpansion.realize {Y : Input 1 → ℝ≥0 → ℝ} {δ cost : ℝ}
    (h : HasRegisterExpansion Y δ cost) :
    ∃ (P : Ensemble 8 1) (D : ℝ), 1 ≤ D ∧ Real.log D ≤ cost ∧ Approximates P Y D δ := by
  obtain ⟨k,c,C,σ,hσ,hσ',hcost,hfit⟩ := h
  refine ⟨population c (fun i => (C i).unit),divisor c σ,one_le_divisor c hσ hσ',?_,?_⟩
  · simpa only [log_divisor c hσ] using hcost
  · apply approximates_of_register_sum c _ hσ Y
    intro u t
    change |(∑ i, c i * ((C i).unit.readout ((C i).trajectory u t) / σ^4)) - Y u t| ≤ δ
    simp_rw [Cascade.readout_eq_term]
    exact hfit u t

end PredictiveMemory.BPhysical
