import PredictiveMemory.UpperScheme
import PredictiveMemory.TheoremAAssembly

/-! Conversion of actual block-error and dimension bounds to the quantified
small-tolerance benchmark in the manuscript. -/

noncomputable section
open Real Filter
open scoped Topology
namespace PredictiveMemory.Upper

def localConstant (n m : ℕ) : ℝ := 640*n*(m+1)*exp 1

theorem schedule_positive {n : ℕ} {L : ℝ} (hL : 1≤L) :
    0<H L ∧ 0<Δ n L ∧ (M n L : ℝ)*Δ n L=2*H L := by
  have hH : 0 < H L := by unfold H; linarith
  have hp : 0 < (M n L:ℝ) := lt_of_lt_of_le (by positivity : 0 < 2*H L*exp (L^α n))
    (Nat.le_ceil _)
  exact ⟨hH, div_pos (by positivity) hp, by unfold Δ; field_simp⟩

theorem physical_error_budget {n : ℕ} (hn : 0<n) (m : ℕ) :
    ∀ᶠ L : ℝ in atTop,
      160*sqrt n*(exp (-(H L)/4) + M n L*(localConstant n m*Δ n L)^(degree n L+1)) ≤ exp (-L)/2 := by
  let C := 1 + 160*sqrt n + localConstant n m
  have hK : 0 ≤ localConstant n m := by unfold localConstant; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  filter_upwards [truncation_budget hn hC,eventually_ge_atTop (1:ℝ)] with L h hL
  apply le_trans _ h
  have hD := (schedule_positive (n:=n) hL).2.1.le
  have hKC : localConstant n m ≤ C := by dsimp [C]; linarith [sqrt_nonneg (n:ℝ)]
  have h₁ : 160*sqrt n ≤ C := by dsimp [C]; linarith
  gcongr

theorem uniform_of_tail {n m : ℕ} (hn : 0<n)
    (tail : ∀ᶠ L : ℝ in atTop, ∀ P : Ensemble n m,
      onlineOrder P (exp (-L)) ≤ (matrixRegisters n m L : ENat)) :
    UniformOnlineBound n m := by
  obtain ⟨C,hC,hgrowth⟩ := matrix_register_growth hn m
  obtain ⟨N,hN⟩ := eventually_atTop.1 tail
  let A := max 1 N
  have ha : 1≤A := le_max_left _ _
  have ha₀ : 0<A := zero_lt_one.trans_le ha
  refine ⟨C,exp (-A),hC,exp_pos _,by simpa using exp_lt_one_iff.mpr (neg_neg_of_pos ha₀),?_⟩
  intro ε hε hsmall
  have hlog := (log_lt_log hε hsmall)
  rw [log_exp] at hlog
  have hL : A < digits ε := by simpa [digits,one_div] using (neg_lt_neg hlog)
  have expL : exp (-(digits ε)) = ε := by simp [digits,one_div,exp_log hε]
  refine ⟨matrixRegisters n m (digits ε), ?_, hgrowth _ (ha.trans hL.le)⟩
  simpa only [expL] using hN (digits ε) ((le_max_right _ _).trans hL.le)

end PredictiveMemory.Upper
