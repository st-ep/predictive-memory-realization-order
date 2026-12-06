import PredictiveMemory.UpperRate
import PredictiveMemory.LowerFamilyRate

noncomputable section
open Filter
namespace PredictiveMemory

/-- Both unrestricted suprema are finite and obey the sharp upper rate at
every sufficiently small positive tolerance, with the same constant. -/
theorem theoremA_upper (n m : ℕ) (hn : 1≤n) :
    ∃ C δ : ℝ, 0<C ∧ 0<δ ∧ δ<1 ∧ ∀ ε : ℝ, 0<ε → ε<δ →
      LogBetween (staticSup n m ε) 0 (C*benchmark n ε) ∧
      LogBetween (onlineSup n m ε) 0 (C*benchmark n ε) := by
  obtain ⟨C,δ,hC,hδ,h1,h⟩ := Upper.uniform_online_bound hn m
  refine ⟨C,δ,hC,hδ,h1,?_⟩
  intro ε he hs
  obtain ⟨q,hq,hlog⟩ := h ε he hs
  have hr : onlineSup n m ε ≤ (q:ENat) := iSup_le hq
  have hsr : staticSup n m ε ≤ onlineSup n m ε := iSup_mono fun P => staticOrder_le_onlineOrder P ε
  have finite {v : ENat} (hv : v ≤ (q:ENat)) : LogBetween v 0 (C*benchmark n ε) := by
    have hvq : (v.toNat:ℝ) ≤ (q:ℝ) := by exact_mod_cast ENat.toNat_le_of_le_coe hv
    refine ⟨v.toNat,(ENat.coe_toNat (hv.trans_lt (ENat.coe_lt_top q)).ne).symm,Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) v.toNat]),?_⟩
    exact (Real.log_le_log (by positivity) (by linarith : 1+(v.toNat:ℝ) ≤ 1+(q:ℝ))).trans hlog
  exact ⟨finite (hsr.trans hr),finite hr⟩

/-- Quantitative physical observation for the explicit scalar-input family is
sufficient to discharge the remaining lower construction. -/
theorem theoremA_of_physical_spheres
    (h : ∀ n : ℕ, ∃ C : ℝ, 0<C ∧ ∀ᶠ k : ℕ in atTop, ∃ (hk : 0<k) (g : ℝ),
      Real.exp (-(C*(Fintype.card (LowerFamily.Index n k):ℝ)^2*k)) ≤ g ∧
      Nonempty (ObservableSphere (LowerFamily.population n k hk) (LowerFamily.N n k) g)) :
    TheoremA := by
  apply theoremA_of_bounds (fun _ m hn _ => Upper.uniform_online_bound hn m)
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨C,hC,hp⟩ := h n
    exact LowerFamily.indexed_of_physical_spheres n hC hp
end PredictiveMemory
