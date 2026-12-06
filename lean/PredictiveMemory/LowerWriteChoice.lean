import PredictiveMemory.LowerFamilyJoint
import PredictiveMemory.LowerWriteSchedule
import PredictiveMemory.LowerPulseChoice

noncomputable section
open Matrix Real
namespace PredictiveMemory.LowerFamily
open LowerPulse

abbrev WritingTest (n k : ℕ) := Finset (Index n k) ⊕ Fin n

def writingTarget {n k : ℕ} : WritingTest n k → Joint n k
  | .inl S => pack (character S) 0
  | .inr j => pack 0 (Pi.single j 1)

theorem target_pairing {n k : ℕ} (a : Joint n k) :
    (∀ S, a ⬝ᵥ writingTarget (.inl S : WritingTest n k) =
      walsh (fun ξ => a (firstIndex ξ)) S) ∧
    (∀ j, a ⬝ᵥ writingTarget (.inr j : WritingTest n k) = a (transverseIndex n k j)) := by
  constructor
  · intro S
    simp only [dotProduct,Fin.sum_univ_add,writingTarget,pack,Fin.addCases_left,Fin.addCases_right,
      Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero,walsh]
    apply Fintype.sum_equiv (Fintype.equivFin _).symm; intro i
    simp [firstIndex]
  · intro j
    simp [dotProduct,Fin.sum_univ_add,writingTarget,pack,Pi.single_apply,transverseIndex]

theorem writing_direction {n k : ℕ} (a : Joint n k) (ha : a ⬝ᵥ a=1) :
    ∃ j : WritingTest n k, 1/(2*((n:ℝ)+1)) ≤ |a ⬝ᵥ writingTarget j| := by
  classical
  let g := 1/(2*((n:ℝ)+1))
  let z := fun ξ : Units n k => a (firstIndex ξ)
  have hg : 0<g := by dsimp [g]; positivity
  obtain ⟨hw,ht⟩ := target_pairing a
  by_contra! bad
  have hws (S : Finset (Index n k)) : (walsh z S)^2 ≤ g^2 := by
    have h := bad (Sum.inl S); rw [hw] at h
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h.le 2
  have hwSum := Finset.sum_le_sum (s:=Finset.univ) (fun S _ => hws S)
  rw [walsh_energy,Finset.sum_const,Finset.card_univ,Fintype.card_finset,nsmul_eq_mul] at hwSum
  push_cast at hwSum
  have hz := (mul_le_mul_iff_right₀ (show (0:ℝ)<2^(Fintype.card (Index n k)) by positivity)).1 hwSum
  have htSum : (∑ j : Fin n, (a (transverseIndex n k j))^2) ≤ n*g^2 := by
    calc _ ≤ ∑ _ : Fin n, g^2 := by
           apply Finset.sum_le_sum; intro j _
           have h := bad (Sum.inr j); rw [ht] at h
           simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h.le 2
         _ = _ := by simp
  have he : (∑ ξ, (z ξ)^2) + (∑ j, (a (transverseIndex n k j))^2) = 1 := by
    rw [← ha,dotProduct,Fin.sum_univ_add]
    congr 1
    · apply Fintype.sum_equiv (Fintype.equivFin _); intro ξ; simp [z,sq,firstIndex]
    · simp [sq,transverseIndex]
  have hsmall : ((n:ℝ)+1)*g^2 < 1 := by
    dsimp [g]; field_simp; nlinarith [Nat.cast_nonneg (α:=ℝ) n,sq_nonneg (n:ℝ)]
  nlinarith only [he,hz,htSum,hsmall]

/-- A componentwise approximation error is paid just once in Euclidean
norm. The same program supplies all coordinates of the column W. -/
theorem writing_probe_choice {n k : ℕ} (a : Joint n k) (ha : a ⬝ᵥ a=1)
    (W : SignedProgram → Joint n k) (Good : SignedProgram → Prop)
    {e B κ : ℝ} (he : 0≤e) (hκ : 0≤κ)
    (hmargin : e*sqrt (N n k+n)+B*κ < 1/(2*((n:ℝ)+1)))
    (tests : ∀ j : WritingTest n k, ∃ L : List (ℝ × SignedProgram),
      (∀ i : Fin L.length, Good L[i].2) ∧ (∑ i : Fin L.length, |L[i].1|) ≤ B ∧
      ∀ b, |writingTarget j b - ∑ i : Fin L.length, L[i].1*W L[i].2 b| ≤ e) :
    ∃ p, Good p ∧ κ ≤ |a ⬝ᵥ W p| := by
  obtain ⟨j,hj⟩ := writing_direction a ha
  obtain ⟨L,hGood,hcost,hfit⟩ := tests j
  let y (b : Fin (N n k+n)) := ∑ i : Fin L.length, L[i].1*W L[i].2 b
  have h1 := l1_le_sqrt_count a (by simpa [dotProduct,sq] using ha)
  simp only [Fintype.card_fin,Nat.cast_add] at h1
  have herr : |a ⬝ᵥ writingTarget j - a ⬝ᵥ y| ≤ e*sqrt (N n k+n) := by
    rw [← dotProduct_sub]
    calc _ ≤ ∑ b, |a b| *|writingTarget j b-y b| := by
           simpa only [dotProduct,abs_mul,Pi.sub_apply] using
             (Finset.abs_sum_le_sum_abs (fun b => a b*(writingTarget j b-y b)) Finset.univ)
         _ ≤ ∑ b, |a b| *e := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hfit b) (abs_nonneg _)
         _ ≤ _ := by rw [← Finset.sum_mul,mul_comm e]; exact mul_le_mul_of_nonneg_right h1 he
  have hy : a ⬝ᵥ y = ∑ i : Fin L.length, L[i].1*(a ⬝ᵥ W L[i].2) := by
    simp only [dotProduct,y,Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro b _; ring
  by_contra! bad
  have hyb : |a ⬝ᵥ y| ≤ B*κ := by
    rw [hy]; apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc _ ≤ ∑ i : Fin L.length, |L[i].1| *κ := by
           apply Finset.sum_le_sum; intro i _; rw [abs_mul]
           exact mul_le_mul_of_nonneg_left (bad _ (hGood i)).le (abs_nonneg _)
         _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hcost hκ
  linarith [abs_sub_abs_le_abs_sub (a ⬝ᵥ writingTarget j) (a ⬝ᵥ y)]
end PredictiveMemory.LowerFamily
