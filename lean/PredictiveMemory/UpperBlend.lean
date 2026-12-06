import PredictiveMemory.UpperGates
import PredictiveMemory.UpperWindow

noncomputable section
open Real
namespace PredictiveMemory.Upper

variable {n m d M : ℕ} {δ η H : ℝ}

def blended (S : BlockScheme n m d δ η) (P : Ensemble n m) (H t : ℝ)
    (z : State ((3*M)*d)) : ℝ :=
  (∑ j : Fin 3, rawBlend H j t *
    S.readWindow P (fun i : Fin M => stateBlock (finProdFinEquiv (j,i)) z)) /
    ∑ j : Fin 3, rawBlend H j t

theorem blend_mass {H : ℝ} (hH : 0<H) (t : ℝ) : 0 < ∑ j : Fin 3, rawBlend H j t := by
  obtain ⟨j,hj⟩ := rawBlend_cover hH t
  exact Finset.sum_pos' (fun j _ => rawBlend_nonneg H j t) ⟨j,Finset.mem_univ _,hj⟩

theorem continuous_blended (S : BlockScheme n m d δ η) (P : Ensemble n m) (hH : 0<H) :
    Continuous (fun p : ℝ × State ((3*M)*d) => blended S P H p.1 p.2) := by
  apply Continuous.div
  · apply continuous_finset_sum
    intro j _
    apply ((rawBlend_continuous H j).comp continuous_fst).mul
    apply (S.continuous_window P).comp
    exact continuous_pi fun i => (block_lipschitz (finProdFinEquiv (j,i))).continuous.comp continuous_snd
  · exact continuous_finset_sum _ (fun j _ => (rawBlend_continuous H j).comp continuous_fst)
  · exact fun p => (blend_mass hH p.1).ne'

theorem blended_error (S : BlockScheme n m d δ η) (P : Ensemble n m) (hH : 0<H)
    (t y E : ℝ) (z : State ((3*M)*d)) (h : ∀ j : Fin 3, 0 < rawBlend H j t →
      |S.readWindow P (fun i : Fin M => stateBlock (finProdFinEquiv (j,i)) z)-y| ≤ E) :
    |blended S P H t z - y| ≤ E := by
  let w := fun j => rawBlend H j t
  let f := fun j => S.readWindow P (fun i : Fin M => stateBlock (finProdFinEquiv (j,i)) z)
  have hsum : ∑ j, w j * f j - (∑ j, w j) * y = ∑ j, w j*(f j-y) := by
    rw [Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _; ring
  change |(∑ j, w j*f j)/(∑ j, w j)-y| ≤ E
  rw [div_sub' (blend_mass hH t).ne',hsum,abs_div,abs_of_pos (blend_mass hH t)]
  apply (div_le_iff₀ (blend_mass hH t)).2
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul,abs_of_nonneg (rawBlend_nonneg H j t),mul_comm E]
  rcases (rawBlend_nonneg H j t).eq_or_lt with he|hp
  · change 0 = w j at he
    change w j * |f j-y| ≤ w j * E
    rw [← he,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left (h j hp) hp.le

end PredictiveMemory.Upper
