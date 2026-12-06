import PredictiveMemory.LowerFamilyLocalTests
import PredictiveMemory.LowerFamilyProbeData
import Mathlib.Analysis.Analytic.Polynomial


/-! Uniform finite lists of chronological positive-time read and write programs
for every Walsh test and every transverse translation. -/
noncomputable section
open Set Metric Finset MvPolynomial Real Filter
open scoped Topology NNReal
namespace PredictiveMemory.LowerFamily.PulseLift
open LowerPulse LieExpr

theorem word_budget (n : ℕ) :
    ∃ C : ℕ, 0<C ∧ ∀ᶠ k : ℕ in atTop, ∀ T : Finset (Index n k) ⊕ Fin (n+1),
      let terms := T.elim (fun S => selectorWords S.toList) translationWords
      weight terms≤(k+1:ℝ)^(C*indexDim n k*k) ∧ ∀ t∈terms, t.2.length≤C*indexDim n k*k := by
  obtain ⟨a,ha,A⟩ := selector_word_bounds n; obtain ⟨b,_,B⟩ := translation_word_bounds n
  let C := a+b
  refine ⟨C,by dsimp [C]; omega,?_⟩
  filter_upwards [eventually_ge_atTop (max 2 C)] with k hk
  have hk2 : 2≤k := (le_max_left ..).trans hk
  have hCk : C≤k := (le_max_right ..).trans hk
  have hd : 1≤ indexDim n k := index_pos n k (by omega)
  have hk1 : 1≤k := by omega
  have hc : 1≤C := by dsimp [C]; omega
  have hg : C≤C*indexDim n k*k := (Nat.le_mul_of_pos_right _ hd).trans (Nat.le_mul_of_pos_right _ hk1)
  intro T; cases T with
  | inl S =>
    obtain ⟨hx,hy⟩ := A k hk2 S.toList
    have hD : a*k*S.toList.length ≤ C*indexDim n k*k := by
      rw [Finset.length_toList,Nat.mul_right_comm]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_add_right _ _) (Finset.card_le_univ _))
    exact ⟨hx.trans (pow_le_pow_right₀ (by simp) hD),fun t ht => (hy t ht).trans hD⟩
  | inr j =>
    obtain ⟨hx,hy⟩ := B j
    have hb : (b:ℝ)≤k+1 := by exact_mod_cast (by dsimp [C] at hCk; omega : b≤k+1)
    refine ⟨hx.trans (hb.trans ?_),fun t ht => (hy t ht).trans ((Nat.le_add_left ..).trans hg)⟩
    simpa using pow_le_pow_right₀ (by simp : 1≤(k+1:ℝ)) (hc.trans hg)

theorem re_sample (f : SignedProgram → ℂ) (a : List Sample) :
    (sampleSum f a).re = sampleSum (fun p => (f p).re) a := by
  induction a with
  | nil => simp [sampleSum]
  | cons u a ih => simp only [sampleSum,List.map_cons,List.sum_cons,Complex.add_re,Complex.real_smul,Complex.re_ofReal_mul,smul_eq_mul] at *; rw [ih]

theorem approx_real {A t y : ℂ} {v : ℝ} (ht : t=(v:ℂ)) {w e : ℝ} (hw : 0≤w)
    (hl : ‖A-t‖*w≤e/2) (hr : ‖A-y‖*w≤e/2) : |v-y.re| *w ≤ e := by
  subst t
  have hh := (norm_sub_le_norm_sub_add_norm_sub (v:ℂ) A y); rw [norm_sub_rev (v:ℂ) A] at hh
  have he := (mul_le_mul_of_nonneg_right hh hw)
  exact (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm ((v:ℂ)-y)) hw).trans (by linarith)

theorem decompose {n : ℕ} (z : Coord ℂ (extra n)) : embed (z ∘ xSlot) (z ∘ ySlot) = z := by
  ext1 i
  refine Fin.addCases (m:=n+1) (n:=n+1) (motive:=fun j => embed (z ∘ xSlot) (z ∘ ySlot) j=z j) ?_ ?_ i
  · exact fun _ => embed_x .. 
  · exact fun _ => embed_y ..

theorem y_norm {n : ℕ} (z : Coord ℂ (extra n)) : ‖z ∘ ySlot‖≤‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm z (ySlot i)

theorem polynomial_analytic {n : ℕ} (p : Poly n) {s : Set (Coord ℂ n)} :
    AnalyticOnNhd ℂ (fun y : Coord ℂ n => aeval y p) s :=
  fun z _ => AnalyticAt.aeval_mvPolynomial (𝕜:=ℂ) (f:=fun x : Coord ℂ n => x)
    (fun j => (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin (n+1) => ℂ) j).analyticAt z) p

end PredictiveMemory.LowerFamily.PulseLift
