import PredictiveMemory.LowerFamilyProbeBasis
import PredictiveMemory.LowerFamilyRecovery

/-! The common sample families at the simultaneous time, error, and coefficient budgets. -/
noncomputable section
open Set Metric Finset MvPolynomial Real Filter
open scoped Topology NNReal
namespace PredictiveMemory.LowerFamily.PulseLift
open LowerPulse LieExpr

/-- The neighborhood exponent, degree multiplier, and pulse-spacing threshold
are chosen before the later scheduling constant K and the polynomial degree k. -/
theorem probe_families (n : ℕ) {ζ : ℝ} (hζ : 0<ζ) :
    ∃ (c : ℝ) (D₀ : ℕ) (K₀ : ℝ), 0<c ∧ 0<D₀ ∧ 0<K₀ ∧ ∀ K, K₀≤K →
    ∃ C : ℝ, 0<C ∧ ∀ᶠ k : ℕ in atTop, ∃ hk : 0<k,
      let d := indexDim n k
      ProbeFamilies (n:=n) hk (exp (-(c*d))) (exp (C*(d:ℝ)^2*k))
        ((D₀*d*k:ℕ)*exp (-(K*d))) ζ := by
  obtain ⟨c,hc,H⟩ := local_tests n (half_pos hζ)
  obtain ⟨D,hD,HD⟩ := word_budget n
  obtain ⟨K₀,hK,Hs⟩ := recovery n D D hD (half_pos hζ)
  refine ⟨c,D,K₀,hc,hD,hK,?_⟩; intro K hK'
  obtain ⟨C,hC,HC⟩ := Hs K hK'; refine ⟨C,hC,?_⟩
  have hsmall := ((tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ((index_tendsto n).const_mul_atTop hc)))).eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1/8))
  filter_upwards [HC,HD,eventually_ge_atTop (4:ℕ),hsmall] with k Hk Hb hk hη
  let η := exp (-(c*indexDim n k))
  have hk0 : 0<k := by omega
  have hη1 : η≤1/8 := hη
  have hx0 : 0≤η := (exp_pos _).le
  let J := D*indexDim n k*k
  let g := (J:ℝ)*exp (-(K*indexDim n k))
  have hy (z : Coord ℂ (extra n)) (hz : ‖z‖≤η) := (base_norm z).trans hz
  have he (z : Coord ℂ (extra n)) (hz : ‖z‖≤η) (ξ : Units n k) (S : Finset (Index n k)) :=
    H k hk ξ S (z ∘ xSlot) (z ∘ ySlot) (hy z hz) ((y_norm z).trans hz)
  refine ⟨hk0,?_⟩; constructor
  · intro S
    obtain ⟨a,ha,hg,hrec⟩ := Hk _ (Hb (.inl S)).1 (Hb (.inl S)).2
    refine ⟨a,⟨ha,hg⟩,?_,?_⟩
    · intro ξ x hx
      have hn := embed_norm hx (show ‖(0:Coord ℂ n)‖≤η by simpa using hx0)
      have H₁ := (H k hk ξ S x 0 hx (by simpa using hx0)).1
      let f := fun y : Coord ℂ (extra n) => aeval y (readObs (1:Poly n))
      let flow := fun s => (readChart hk0 ξ s).flow
      have H₂ := hrec _ (readChart hk0 ξ) f _ (hn.trans hη1) (polynomial_analytic _) (fun z hz => read_observable_bound z (by linarith [mem_ball_zero_iff.mp hz]))
      change ‖wordSum _ f (embed x 0) (selectorWords S.toList) - _‖ * _ ≤ _ at H₂
      rw [show wordSum _ f (embed x 0) (selectorWords S.toList) = _ from (read_lie_sum ξ (embed x 0) S.toList).symm] at H₂
      have hh := approx_real rfl (sqrt_nonneg _) H₁ H₂
      rw [re_sample] at hh; exact hh
    · intro ξ i z hz hS
      have H₁ := (he z hz ξ S).2.1 i hS; rw [decompose] at H₁
      let f := fun y : Coord ℂ (extra n) => aeval y (writeObs (basisRow i) (B ξ))
      have H₂ := hrec _ (writeChart hk0 ξ (basisRow i) (basisRow_bound i)) f z (hz.trans hη1) (polynomial_analytic _) (fun z' hz' => write_observable_bound hk0 ξ _ (basisRow_bound i) z' (by linarith [mem_ball_zero_iff.mp hz']))
      change ‖wordSum _ f z (selectorWords S.toList) - _‖ * _ ≤ _ at H₂
      rw [show wordSum _ f z (selectorWords S.toList) = _ from (write_lie_sum ξ (basisRow i) z S.toList).symm] at H₂
      have ht : (if i=0 then (((-1:ℝ)^S.card*(1/8)*character S ξ):ℂ) else 0) = (walshTarget S ξ i : ℂ) := by unfold walshTarget; split_ifs <;> simp
      have hh := approx_real ht (sqrt_nonneg _) H₁ H₂
      rw [re_sample] at hh; exact hh
  · intro j
    obtain ⟨a,ha,hg,hrec⟩ := Hk _ (Hb (.inr j)).1 (Hb (.inr j)).2
    refine ⟨a,⟨ha,hg⟩,?_⟩; intro ξ i z hz
    have H₁ := (he z hz ξ ∅).2.2 i j; rw [decompose] at H₁
    let f := fun y : Coord ℂ (extra n) => aeval y (writeObs (basisRow i) (B ξ))
    have H₂ := hrec _ (writeChart hk0 ξ (basisRow i) (basisRow_bound i)) f z (hz.trans hη1) (polynomial_analytic _) (fun z' hz' => write_observable_bound hk0 ξ _ (basisRow_bound i) z' (by linarith [mem_ball_zero_iff.mp hz']))
    change ‖wordSum _ f z (translationWords j) - _‖ * _ ≤ _ at H₂
    rw [show wordSum _ f z (translationWords j) = _ from (translation_lie_sum ξ (basisRow i) z j).symm] at H₂
    have ht : (if i=j then (1:ℂ) else 0) = Complex.ofReal (if i=j then (1:ℝ) else 0) := by split_ifs <;> simp
    have hh := approx_real (v:=if i=j then (1:ℝ) else 0) ht (sqrt_nonneg _) H₁ H₂
    rw [re_sample] at hh; exact hh

end PredictiveMemory.LowerFamily.PulseLift
