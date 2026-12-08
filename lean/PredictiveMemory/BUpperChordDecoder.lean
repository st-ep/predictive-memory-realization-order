import PredictiveMemory.BUpperChordFeatures
import PredictiveMemory.BUpperMomentReadout

/-! The moment lookup budget of Appendix H for the actual conditional
chord library and all future observation tests. -/
noncomputable section
open Set Metric Real Filter
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

theorem moment_degrees : ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
    ∃ d : ℕ, (d:ℝ) ≤ C*L ∧ 40*(1/2:ℝ)^d ≤ exp (-L)/64 := by
  let c := (1 + log 2560)/log 2
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hlog : 0 ≤ log 2560 := log_nonneg (by norm_num)
  have hc : 0 ≤ c := div_nonneg (by linarith) h₂.le
  refine ⟨c+1,by positivity,fun L hL => ?_⟩
  let d := ⌈c*L⌉₊
  have hlo : c*L ≤ (d:ℝ) := Nat.le_ceil _
  have hhi : (d:ℝ) < c*L+1 := Nat.ceil_lt_add_one (mul_nonneg hc (zero_le_one.trans hL))
  refine ⟨d,by linarith,?_⟩
  have ec : c*log 2 = 1 + log 2560 := div_mul_cancel₀ _ h₂.ne'
  have hD : L + log 2560 ≤ (d:ℝ)*log 2 := by
    calc L + log 2560 ≤ (1+log 2560)*L := by nlinarith only [mul_le_mul_of_nonneg_right hL hlog]
         _ = c*L*log 2 := by rw [←ec]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hlo h₂.le
  have hpow : (1/2:ℝ)^d = exp (-((d:ℝ)*log 2)) := by
    nth_rw 1 [show (1/2:ℝ)=exp (-log 2) by rw [exp_neg,exp_log (by norm_num)]; ring]
    rw [←exp_nat_mul]; congr 1; ring
  rw [hpow]
  have H := exp_le_exp.mpr (neg_le_neg hD)
  rw [neg_add,exp_add,exp_neg (log 2560),exp_log (by norm_num)] at H
  linarith only [H]

/-- A genuine positive moment decoder with uniformly O_n(L) evolving moments.
A single basis and a single decode law work for every measured future, and
the approximation charge scales with the true compressed mass. -/
theorem conditional_moment_decoder (n : ℕ) (hn : 1 ≤ n) : ∃ C : ℝ, 0 < C ∧
    ∀ L : ℝ, 1 ≤ L → ∃ D : ℕ, (D:ℝ) ≤ C*L ∧
    ∀ (P : Ensemble n 1) (T : ℝ≥0) (a b : Past 1 T) (N : ℕ) (node : Fin N → unitInterval),
    ∃ φ : Fin D → Fin N → ℝ, (∀ j i, |φ j i| ≤ 1) ∧
    ∀ M τ : ℝ, 0 ≤ M → 0 < τ → ∃ ν : ℝ, 0 < ν ∧ ∃ decode : State D → State N,
      LocallyLipschitz decode ∧ (∀ y, (∀ i, 0 ≤ decode y i) ∧ ∑ i, decode y i ≤ M) ∧
      ∀ (μ : boundedAtoms N M) (y : State D), dist y (momentTable φ μ.val) ≤ ν → ∀ (v : Input 1) (t : ℝ≥0),
        let f := fun i => cutOutput P T (chordPast a b (node i)) v t
        |atomRead (decode y) f - atomRead μ.val f| ≤ 2*(exp (-L)/64)*(∑ i, μ.val i) + τ := by
  obtain ⟨ρ,hρ,H⟩ := chordHolomorphy_proved n hn
  obtain ⟨K,_,hK⟩ := chord_moment_features hρ
  obtain ⟨A,hA,hdegree⟩ := moment_degrees
  refine ⟨(K:ℝ)*A+1,by positivity,fun L hL => ?_⟩
  obtain ⟨d,hd,hsmall⟩ := hdegree L hL
  refine ⟨K*d+1,?_,fun P T a b N node => ?_⟩
  · push_cast; nlinarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) K),hL]
  · obtain ⟨φ,h₀,hφ,htest⟩ := hK d N node
    refine ⟨φ,hφ,fun M τ hM hτ => ?_⟩
    obtain ⟨ν,hν,decode,hdec,hpos,hm⟩ := positive_moment_readout φ hφ 0 h₀ hM (by norm_num : (0:ℝ) ≤ 20)
      (by positivity : 0 ≤ exp (-L)/64) hτ
    refine ⟨ν,hν,decode,hdec,hpos,fun μ y hy v t => ?_⟩
    obtain ⟨F,hF,hB,hreal⟩ := H P T a b v t
    obtain ⟨c,hc,he⟩ := htest F hF hB
    apply hm μ y hy _ c hc
    intro i
    simpa only [hreal,Complex.ofReal_re] using (he i).trans hsmall

end PredictiveMemory.Cubic
