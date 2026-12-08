import PredictiveMemory.BPhysicalFilterForcing
import PredictiveMemory.BPhysicalReturnRow

/-! The return correction occupies half the available tube radius in both
pole laws. The other half remains available for the independent internal
spatial insertions of the same cascade. -/
noncomputable section
open Set Real Finset MeasureTheory
namespace PredictiveMemory.BPhysical.ReturnModulation

def halfLaw {p : ℕ} (arm : Fin p → Bool) (read : Bool) (B y : Fin p → ℝ)
    (f : (i : Fin p) → TubeFunction 4 (B i)) (hB : ∀ i, 0 ≤ B i) (hy : ∀ i, |y i| ≤ 1) :
    TubeFunction 4 (1/2) :=
  let hb := width_budget B hB
  ((law arm read B (width B) y f hB (fun i => (hb.1 i).1) hy hb.2).scaled (1/2)).widen (by norm_num)

theorem half_val {p : ℕ} (arm : Fin p → Bool) (read : Bool) (B y : Fin p → ℝ)
    (f : (i : Fin p) → TubeFunction 4 (B i)) (hB : ∀ i, 0 ≤ B i) (hy : ∀ i, |y i| ≤ 1) (X : State 4) :
    (halfLaw arm read B y f hB hy).val X /8192 =
      ∑ i, (if arm i = read then width B i/2*y i else 0)*(f i).val X := by
  dsimp only [halfLaw,TubeFunction.widen,TubeFunction.scaled]
  rw [mul_div_assoc,law_val,Finset.mul_sum]
  apply sum_congr rfl; intro i _; split <;> ring

theorem sampled_half {p d : ℕ} (hd : 1 ≤ d) (arm : Fin p → Bool) (B : Fin p → ℝ)
    (f : (i : Fin p) → TubeFunction 4 (B i)) (hB : ∀ i, 0 ≤ B i) :
    ∃ (κ : Type) (_ : Fintype κ) (w : κ → ℝ) (b : κ → Bool → TubeFunction 4 (1/2)),
        (∑ j, |w j|) ≤ ∏ i, (((d:ℝ)+1)*(2*d+1)/(width B i/2)) ∧
        ∀ (X : ℝ → State 4) (l r : Bool → ℝ),
          (∀ i a, IntervalIntegrable (fun t => (f i).val (X t)) volume (l a) (r a)) →
          (∀ i, (∫ t in l (arm i)..r (arm i), (f i).val (X t))^2 ≤ d) →
          |(∑ j, w j*multiplier (fun a => (b j a).widen (by norm_num)) X l r) -
            ∏ i, (∫ t in l (arm i)..r (arm i), (f i).val (X t))| ≤ p*(1/2:ℝ)^d*((d:ℝ)+1)^p := by
  have h := width_budget B hB
  let σ := fun i => width B i/2
  have hσ (i) : 0 < σ i := half_pos (h.1 i).1
  have hσ' (i) : σ i ≤ 1 := by dsimp [σ]; linarith [(h.1 i).2]
  obtain ⟨κ,_,w,y,hy,hw,he⟩ := SignedSampling.exists_product hd σ hσ hσ'
  refine ⟨κ,‹Fintype κ›,w,fun j a => halfLaw arm a B (y j) f hB (hy j),hw,?_⟩
  intro X l r hi hsq
  let I := fun i => ∫ t in l (arm i)..r (arm i), (f i).val (X t)
  have e (j) (a : Bool) : (∫ t in l a..r a, (halfLaw arm a B (y j) f hB (hy j)).val (X t)/8192) =
      ∑ i, (if arm i=a then σ i*y j i else 0)*∫ t in l a..r a, (f i).val (X t) := by
    simp_rw [half_val]
    rw [intervalIntegral.integral_finset_sum fun i _ => (hi i a).const_mul _]
    simp only [intervalIntegral.integral_const_mul,σ]
  have mult (j) : multiplier (fun a => (halfLaw arm a B (y j) f hB (hy j)).widen (by norm_num)) X l r =
      exp (∑ i, σ i*y j i*I i) := by
    unfold multiplier; dsimp only [TubeFunction.widen]
    rw [e,e,←sum_add_distrib]
    congr 1; apply sum_congr rfl; intro i _
    cases hi : arm i <;> simp [I,hi]
  simp_rw [mult]; exact he I hsq

end PredictiveMemory.BPhysical.ReturnModulation
