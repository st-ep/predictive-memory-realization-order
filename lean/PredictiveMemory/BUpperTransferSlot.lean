import PredictiveMemory.BUpperDetailedSlot

/-! The permanent positive and negative summary slots in the actual clocked field. -/
noncomputable section
open Set Metric MeasureTheory Real
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

/-- On a copy strip the permanent register reads the frozen group target.
Its incoming discrepancy is contracted by exp(-K). The target can depend
on the observation-independent frozen data of the completed group. -/
theorem transfer_slot_error {q B D h : ℕ} {R : ℝ} (phase : ℝ → Control h)
    (gate decay : Control h → State (registerCount q B D))
    (mom : Control h × State (registerCount q B D) → State D)
    (summary : Control h × State (registerCount q B D) → State (registerCount q B D))
    (u : Input 1) (X : ℝ → State (registerCount q B D)) {z₀ : State (registerCount q B D)} {T : ℝ≥0}
    (hx : MeasurableODE.Path (fun s x => recorderVelocity phase R (wordForcing gate mom summary) decay s x ((inputRep u).val s)) z₀ T X)
    (j : SummarySlot B) (k : Fin D) {a b K F : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (ρ : ℝ → ℝ) (hc : Continuous ρ) (hunit : (∫ t in a..b, ρ t) = 1)
    (ready : ∀ s ∈ Icc a b, let i : Fin (registerCount q B D) := registerAddress (.inr (.inr (j,k)))
        gate (phase s) i = K*ρ s ∧ decay (phase s) i = K*ρ s ∧ summary (phase s,clipRegister R (X s)) i = F) :
    let i : Fin (registerCount q B D) := registerAddress (.inr (.inr (j,k)))
    |X b i-F| = exp (-K)*|X a i-F| := by
  let i : Fin (registerCount q B D) := registerAddress (.inr (.inr (j,k)))
  have hs := onCell_coord i (Upper.onCell_of_path hx ha hab hb)
  have h := hs.congr_field (g:=fun t => (K*ρ t) • (F-X t i)) hab (by
    intro s ht
    obtain ⟨hg,hd,hF⟩ := ready s ht
    change gate (phase s) i * signedLetter (registerLetter (registerAddress.symm i)) _ * _ - decay (phase s) i * X s i = _
    rw [hg,hd]
    simp only [i,Equiv.symm_apply_apply,registerLetter,signedLetter,if_true,mul_one,registerSource,RegisterSource.eval,hF,smul_eq_mul]
    ring)
  exact frozen_summary_copy hab ρ hc hunit F h

end PredictiveMemory.Cubic
