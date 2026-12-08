import PredictiveMemory.BExperimentBankFamily
import PredictiveMemory.CubicPackedRegisters
import PredictiveMemory.BPhysicalReturnTables
import PredictiveMemory.CubicReturnSelection
import PredictiveMemory.BPhysicalTestGrowth

/-! The physical score approximation and the lower half of Theorem B.
The finite law and its positive ensemble are selected at each index before
the pair of genuine histories and before any candidate simulator. -/
noncomputable section
open Real Filter Finset
open scoped NNReal
namespace PredictiveMemory.CubicExperiment.Packing
open BPhysical PhaseGate ReturnBudget

private theorem full_return_tables {a r : ℝ} (s : Scales a) (hr : s.e < r)
    {p : ℕ} (A : MaskSpectrum.Budget p 1)
    (chooseIndices : ∀ᶠ N : ℕ in atTop, ∃ i : Indices, i.Valid (horizon N) ∧
      i.totalMass (cap s.γ N) A.M (horizon N) ≤ exp N ∧
      i.totalError (cap s.γ N) A.M A.c (Gevrey.order p)⁻¹ (horizon N) ≤ exp (-((N:ℝ)^s.α))) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, |x| ≤ 1 →
      ∃ T : ReturnRows.Table, ReturnBounds N r s.γ s.α x p T := by
  filter_upwards [chooseIndices,RootDetector.pair_size_eventually p s.span.1 (s.span.2.2.1.trans hr)] with N choice bound x hx
  obtain ⟨i,valid,mass,error⟩ := choice
  obtain ⟨T,entr,comp⟩ := ReturnRows.finite_table A hx i ((N:ℝ)^s.γ) (horizon N) valid
  refine ⟨T,entr.trans mass,?_,fun u l t a b d => (comp u l t a b d).trans error⟩
  intro u l t a b d
  let Y := RootDetector.test p x ((N:ℝ)^s.γ) u (l false) (t false)*
    RootDetector.test p x ((N:ℝ)^s.γ) u (l true) (t true)
  have err : |T.eval u l t-Y| ≤ 1 := ((comp u l t a b d).trans error).trans
    (exp_le_one_iff.mpr (neg_nonpos.mpr (rpow_nonneg (Nat.cast_nonneg N) _)))
  have test : |Y|+1 ≤ exp ((N:ℝ)^r) := bound x u l t a b d
  exact ((abs_sub_le (T.eval u l t) Y 0).trans_eq' (by rw [sub_zero])).trans
    (by rw [sub_zero]; linarith only [err,test])

private theorem packed_registers {a c B : ℝ} (s : Scales a) (hc : 0 < c)
    (small : ∀ m, ∑ j ∈ range m, SpatialBell.radius c s.β₀ j ≤ 1/4) {R : ℕ} (hR : 0 < R) (hB : 0 < B)
    :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (hn : 1 < (N:ℝ)) (hs : 0 < count (2/100) (margin N) (width s N) s.k),
      HasRegisterExpansion (designAt s (-1/100) (2/100) c 1 R N hn hs).score ((N:ℝ)^(-B)) (C*N*log N) := by
  obtain ⟨r,h,he,hrh,hβ,hα,hg,hr,_⟩ := exponents s
  obtain ⟨p,hp⟩ := choose_gevrey s.fourier.2.1
  let spec := MaskSpectrum.budget p 1
  have rows := full_return_tables s he spec (indices_eventually s spec.M_ge spec.c_pos hp)
  exact registers_of_return_bounds s hc small hR hB he hr hrh hβ hα hg p rows

/-- Proposition I.4 for the chosen kernels. Every finite, positively weighted
eight-state population is fixed before the input and observation time. -/
theorem eight_state_score_approximation {a c B : ℝ} (s : Scales a) (hc : 0 < c)
    (small : ∀ m, ∑ j ∈ range m, SpatialBell.radius c s.β₀ j ≤ 1/4) {R : ℕ} (hR : 0 < R) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (hn : 1 < (N:ℝ)) (hs : 0 < count (2/100) (margin N) (width s N) s.k),
      ∃ (P : Ensemble 8 1) (divisor : ℝ), 1 ≤ divisor ∧ log divisor ≤ C*N*log N ∧
        ∀ (u : Input 1) (t : ℝ≥0),
        |divisor*output P u t - (designAt s (-1/100) (2/100) c 1 R N hn hs).score u t| ≤ (N:ℝ)^(-B) := by
  obtain ⟨C,cp,H⟩ := packed_registers s hc small hR hB
  refine ⟨C,cp,?_⟩
  filter_upwards [H] with N h hn hs
  exact (h hn hs).realize

theorem packedPhysicalExpansion_proved : PackedPhysicalExpansion := by
  intro a s c hc small R hR B hB
  exact ⟨1,packed_registers s hc small hR hB⟩

theorem cubicLower_proved : CubicLower :=
  cubicLower_of_packedPhysicalExpansion packedPhysicalExpansion_proved

end PredictiveMemory.CubicExperiment.Packing
