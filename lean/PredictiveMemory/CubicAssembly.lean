import PredictiveMemory.Statements

/-! The two halves of Theorem B and the step that joins them. -/

namespace PredictiveMemory

/-- Target for the lower bound. For every `n ≥ 8` and every `η > 0`, at every
sufficiently small `ε` one population with a one-number handoff at `ε/64` has
finite online order at least `L^(3-η)` at `ε`. -/
def CubicLower : Prop :=
  ∀ n : ℕ, 8 ≤ n → ∀ η : ℝ, 0 < η →
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∃ (P : Ensemble n 1) (r : ℕ), staticOrder P (ε / 64) ≤ 1 ∧
        onlineOrder P ε = (r : ENat) ∧ digits ε ^ ((3 : ℝ) - η) ≤ (r : ℝ)

theorem theoremB_of_halves (hU : CubicUpper) (hL : CubicLower) : TheoremB := by
  refine ⟨hU, ?_⟩
  intro n hn η hη
  obtain ⟨δ₁, hδ₁, hδ₁', h₁⟩ := hU n (by omega) η hη
  obtain ⟨δ₂, hδ₂, _, h₂⟩ := hL n hn η hη
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, lt_of_le_of_lt (min_le_left _ _) hδ₁', ?_⟩
  intro ε hε hεδ
  obtain ⟨k, hk, hkU⟩ := h₁ ε hε (lt_of_lt_of_le hεδ (min_le_left _ _))
  obtain ⟨P, r, hs, hr, hrL⟩ := h₂ ε hε (lt_of_lt_of_le hεδ (min_le_right _ _))
  refine ⟨k, hk, ?_, hkU⟩
  have hle : (r : ENat) ≤ (k : ENat) := by
    rw [← hk, ← hr]
    exact le_sSup ⟨P, hs, rfl⟩
  have hrk : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
  exact hrL.trans hrk

end PredictiveMemory
