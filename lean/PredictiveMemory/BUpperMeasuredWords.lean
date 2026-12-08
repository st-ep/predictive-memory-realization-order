import PredictiveMemory.BUpperCommonQueries

/-! The sampled coefficient in each physical true or coarse remainder
may be evaluated on chord atoms uniformly close under every admissible
continuation. Each atom sees the same pulse and later query. -/
noncomputable section
open Set Filter Metric Finset Real
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

def PhysicalWordRule (n q : ℕ) (A : PulseBank) (δ : ℝ) : Prop :=
  ∀ (U : NormalizedUnit n 1) (x : Control n) (τ : Observation 1) (g : Upper.CState n → ℂ),
    DifferentiableOn ℂ g (ball (Upper.complexify x.val) (pulseRange n)) →
    (∀ z ∈ ball (Upper.complexify x.val) (pulseRange n), ‖g z‖ ≤ 20) →
    (∀ z : Control n, dist z.val x.val < pulseRange n → g (Upper.complexify z.val) = (unitTest U z τ:ℂ)) →
    ∀ (w : List (Fin 2)), w.length ≤ q → ∀ y : Control n, dist y.val x.val ≤ pulseRange n/8 →
      |(Upper.wordOp U w g (Upper.complexify y.val)).re - A.query w (unitTest U y) τ| ≤ δ

theorem physical_word_rule (n q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∃ A : PulseBank,
      (∀ w : List (Fin 2), A.mass w ≤ (C*L^2)^w.length) ∧ PhysicalWordRule n q A (exp (-L)/64) := by
  obtain ⟨C,hC,hbank⟩ := uniform_word_sampler n q
  refine ⟨C,hC,?_⟩
  filter_upwards [hbank] with L hL
  obtain ⟨A,hA,h⟩ := hL
  refine ⟨A,hA,?_⟩
  intro U x τ g hg hb hreal w hw y hy
  obtain ⟨h₁,h₂⟩ := h U x g hg hb w hw y hy
  rw [h₂ (terminalTest U τ) (fun z hz => (hreal z hz).trans (terminalTest_real U τ z).symm), A.word_as_query] at h₁
  exact (Complex.abs_re_le_norm (_-_)).trans h₁

theorem PulseBank.query_on_atoms (A : PulseBank) {n N : ℕ} (P : Ensemble n 1) (y : Fin P.population → Control n)
    (w : List (Fin 2)) (τ : Observation 1) (p : Fin N → ℝ) (node : Fin N → Observation 1 → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k = 1) {E : ℝ}
    (hd : ∀ k, 0 < p k → ∀ μ, |jointTest P y μ-node k μ| ≤ E) :
    |A.query w (jointTest P y) τ - ∑ k, p k * A.query w (node k) τ| ≤ A.mass w * E := by
  rw [← A.query_combination]
  apply A.query_distance
  intro μ
  have he : jointTest P y μ = ∑ k, p k * jointTest P y μ := by rw [← Finset.sum_mul,hs,one_mul]
  nth_rw 1 [he]
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ k, p k * E := by
          apply Finset.sum_le_sum
          intro k _
          rw [←mul_sub, abs_mul,abs_of_nonneg (hp k)]
          rcases (hp k).eq_or_lt with hk|hk
          · simp [←hk]
          · exact mul_le_mul_of_nonneg_left (hd k hk μ) (hp k)
    _ = E := by rw [←Finset.sum_mul,hs,one_mul]

/-- The physical coefficient before applying the recorder letter's separate sign. -/
def jointWord {n : ℕ} (P : Ensemble n 1) (g : Fin P.population → Upper.CState n → ℂ)
    (w : List (Fin 2)) (y : Fin P.population → Control n) : ℝ :=
  ∑ i, P.weight i * (Upper.wordOp (P.unit i) w (g i) (Upper.complexify (y i).val)).re

/-- The error is `δ + W δ'` for the ensemble coefficient; neither the
number of units nor the number of atoms multiplies the error. In particular
the prestart and coarse transports can both take `δ' = 11 * δ`. -/
theorem measured_word_estimate {n q N : ℕ} {A : PulseBank} {δ E : ℝ}
    (rule : PhysicalWordRule n q A δ) (P : Ensemble n 1) (x y : Fin P.population → Control n)
    (τ : Observation 1) (g : Fin P.population → Upper.CState n → ℂ)
    (hg : ∀ i, DifferentiableOn ℂ (g i) (ball (Upper.complexify (x i).val) (pulseRange n)))
    (hb : ∀ i z, z ∈ ball (Upper.complexify (x i).val) (pulseRange n) → ‖g i z‖ ≤ 20)
    (hreal : ∀ i (z : Control n), dist z.val (x i).val < pulseRange n →
      g i (Upper.complexify z.val) = (unitTest (P.unit i) z τ : ℂ))
    (hnear : ∀ i, dist (y i).val (x i).val ≤ pulseRange n/8)
    (w : List (Fin 2)) (hw : w.length ≤ q) (p : Fin N → ℝ) (node : Fin N → Observation 1 → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hs : ∑ k, p k = 1)
    (hd : ∀ k, 0 < p k → ∀ μ, |jointTest P y μ - node k μ| ≤ E) :
    |jointWord P g w y - ∑ k, p k * A.query w (node k) τ| ≤ δ + A.mass w * E := by
  apply (abs_sub_le _ (A.query w (jointTest P y) τ) _).trans
  refine add_le_add ?_ (A.query_on_atoms P y w τ p node hp hs hd)
  unfold jointTest jointWord
  rw [A.query_combination,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i, P.weight i * δ := by
          apply Finset.sum_le_sum
          intro i _
          rw [←mul_sub,abs_mul,abs_of_pos (P.weight_pos i)]
          exact mul_le_mul_of_nonneg_left
            (rule (P.unit i) (x i) τ (g i) (hg i) (hb i) (hreal i) w hw (y i) (hnear i)) (P.weight_pos i).le
    _ = δ := by rw [←Finset.sum_mul,P.weight_sum,one_mul]

end PredictiveMemory.Cubic
