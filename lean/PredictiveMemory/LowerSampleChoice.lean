import PredictiveMemory.LowerWriteOracle
import PredictiveMemory.LowerWriteChoice
import PredictiveMemory.LowerFamilyRead

noncomputable section
open Set Finset Matrix Real
open scoped NNReal
namespace PredictiveMemory.LowerPulse

theorem sample_sum_fin {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : SignedProgram → E)
    (L : List Sample) : sampleSum f L = ∑ j : Fin L.length, L[j].1 • f L[j].2 := by
  unfold sampleSum
  rw [← List.ofFn_getElem_eq_map,List.sum_ofFn]; rfl

theorem sample_weight_fin (L : List Sample) : sampleWeight L = ∑ j : Fin L.length, |L[j].1| := by
  unfold sampleWeight
  rw [← List.ofFn_getElem_eq_map,List.sum_ofFn]; rfl

end PredictiveMemory.LowerPulse
namespace PredictiveMemory.LowerFamily.PulseLift
open LowerPulse

def localWritingTarget {n k : ℕ} (t : WritingTest n k) (ξ : Units n k) (i : Fin (n+1)) :=
  writingTarget t (localIndex ξ i)

theorem localWritingTarget_character {n k : ℕ} (S : Finset (Index n k)) (ξ : Units n k) (i : Fin (n+1)) :
    localWritingTarget (.inl S) ξ i = if i=0 then character S ξ else 0 := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [localWritingTarget,writingTarget,localIndex]

theorem localWritingTarget_transverse {n k : ℕ} (j : Fin n) (ξ : Units n k) (i : Fin (n+1)) :
    localWritingTarget (.inr j) ξ i = if i=j.succ then 1 else 0 := by
  refine Fin.cases ?_ (fun b => ?_) i <;> simp [localWritingTarget,writingTarget,localIndex,Pi.single_apply,Ne.symm (Fin.succ_ne_zero j)]

theorem writing_oracle_of_samples {n k : ℕ} (hk : 0<k) (ξ₀ : Units n k)
    {η κ e B : ℝ} {g : ℝ≥0} (he : 0≤e) (hκ : 0≤κ)
    (hmargin : e*sqrt ((N n k:ℝ)+n)+B*κ < 1/(2*((n:ℝ)+1)))
    (tests : ∀ t : WritingTest n k, ∃ L : List Sample, sampleWeight L ≤ B ∧
      (∀ v∈L, programDuration v.2 ≤ g) ∧ ∀ ξ i (z : Coord ℂ (extra n)), ‖z‖≤η →
        (∀ j, (z j).im=0) →
        |localWritingTarget t ξ i - sampleSum (writeSample hk ξ i z) L| ≤ e) :
    WritingOracle hk ξ₀ η κ g := by
  intro z hsize hr a ha
  apply writing_probe_choice a ha _ (fun p => programDuration p≤g) he hκ hmargin
  intro t
  obtain ⟨L,hb,hg,hl⟩ := tests t
  refine ⟨L,fun i => hg _ (List.getElem_mem ..),by rwa [sample_weight_fin] at hb,?_⟩
  intro j
  have hf := hl (selectedUnit ξ₀ j) (selectedCoord n k j) (z (selectedUnit ξ₀ j) (selectedCoord n k j))
    (hsize (selectedUnit ξ₀ j) (selectedCoord n k j)) (hr (selectedUnit ξ₀ j) (selectedCoord n k j))
  simpa only [localWritingTarget,selectedIndex,sample_sum_fin,smul_eq_mul] using hf
end PredictiveMemory.LowerFamily.PulseLift
