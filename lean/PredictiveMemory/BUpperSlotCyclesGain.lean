import PredictiveMemory.BUpperSlotCyclesEntry

/-! One fixed erase gain for every admissible input, moment feedback,
register and repeat. The size bound S on the fixed summary lookup is
chosen before the erase gain, and the latter changes no data speed. -/
noncomputable section
open Set Metric MeasureTheory Real
open scoped NNReal Topology
namespace PredictiveMemory.Cubic.Schedule.Grid
variable {B q D : ℕ} (G : Grid B)

theorem choose_erase (q D : ℕ) {K R S e : ℝ} (hK : 0 ≤ K) (hR : 1 ≤ R) (hS : R ≤ S) (he : 0 < e) :
    ∃ F : ℝ, 1 ≤ F ∧ ∀
      (mom : Clock q B D × State (registerCount q B D) → State D)
      (summary : Clock q B D × State (registerCount q B D) → State (registerCount q B D))
      (u : Input 1) (v : State D) (X : ℝ → State (registerCount q B D)),
      G.RecorderPath K F R mom summary u (initialRegisters v) X → (∀ k, |v k| ≤ 1) →
      (∀ t k, |mom (G.clockPhase K F t,clipRegister R (X t)) k| ≤ 1) →
      (∀ t k, |summary (G.clockPhase K F t,clipRegister R (X t)) k| ≤ S) →
      ∀ i t, 0 ≤ t → exp (-F)*|X t i| ≤ e := by
  let C := G.forceCap q D K S
  have hs₀ := (zero_le_one.trans hR).trans hS
  have hC : 0 ≤ C := by dsimp [C,forceCap];positivity
  have hM : 0 ≤ rawBudget 1 C G.H := by dsimp [rawBudget];positivity [G.H_pos]
  obtain ⟨F,hF,herror⟩ := WordPath.erase_gain he hM
  refine ⟨F,hF,fun mom summary u v X hx hv hm hs i t ht => ?_⟩
  obtain ⟨i,rfl⟩ := registerAddress.surjective i
  have hinit (r : Fin (registerCount q B D)) : |X 0 r| ≤ 1 := by
    obtain ⟨r,rfl⟩ := registerAddress.surjective r
    rw [G.initial_value hx r,←initialRegisters_at]
    exact initialRegisters_bounded v hv _
  exact (mul_le_mul_of_nonneg_left (G.row_bound hx hR hS hK hF hm hs hinit i ht) (exp_pos _).le).trans herror

end PredictiveMemory.Cubic.Schedule.Grid
