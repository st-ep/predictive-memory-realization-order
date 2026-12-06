import PredictiveMemory.UpperJetAlgebra
import PredictiveMemory.UpperCount

/-! The derivatives occurring in left jet differentiation inject into the
weighted multiplicity arrays counted by the generating product. -/
noncomputable section
open Finset
namespace PredictiveMemory.Upper

def boundedLabel {n m D : ℕ} (j : Jet n m D) : JetLabel n m :=
  ⟨j.1,j.2.1,∑ i : Fin n, Multiset.replicate (j.2.2 i).val i⟩

theorem boundedLabel_count {n m D : ℕ} (j : Jet n m D) (i : Fin n) :
    (boundedLabel j).2.2.count i = (j.2.2 i).val := by
  simp [boundedLabel, Multiset.count_sum', Multiset.count_replicate]

theorem boundedLabel_weight {n m D : ℕ} (j : Jet n m D) :
    labelWeight (boundedLabel j) = jetWeight j := by
  simp [boundedLabel, labelWeight, jetWeight, Multiset.card_sum]

theorem boundedLabel_inj {n m D : ℕ} : Function.Injective (@boundedLabel n m D) := by
  intro j k he
  apply Prod.ext (x:=j) (y:=k) (congrArg (fun a : JetLabel n m => a.1) he)
  apply Prod.ext (x:=j.2) (y:=k.2) (congrArg (fun a : JetLabel n m => a.2.1) he)
  funext i
  apply Fin.ext
  simpa [boundedLabel_count] using congrArg (fun a : JetLabel n m => a.2.2.count i) he

theorem label_covered {n m D : ℕ} (a : JetLabel n m) (ha : labelWeight a ≤ D) :
    ∃ j : Jet n m D, boundedLabel j = a := by
  let j : Jet n m D := ⟨a.1,a.2.1, fun i => ⟨a.2.2.count i, by
    have h := Multiset.count_le_card i a.2.2
    dsimp [labelWeight] at ha
    omega⟩⟩
  refine ⟨j,Prod.ext rfl (Prod.ext rfl (Multiset.ext.mpr ?_))⟩
  exact fun i => boundedLabel_count j i

theorem product_card_le {n m : ℕ} (v : JetProduct n m) : v.card ≤ productWeight v := by
  induction v using Multiset.induction_on with
  | empty => simp [productWeight]
  | cons a v ih => simp [productWeight, labelWeight] at ih ⊢; omega

theorem member_weight_le {n m : ℕ} {v : JetProduct n m} {a : JetLabel n m} (ha : a∈v) :
    labelWeight a ≤ productWeight v := by
  have h := congrArg productWeight (Multiset.cons_erase ha)
  simp [productWeight] at h ⊢
  omega

theorem weight_sum_count {n m D : ℕ} (v : JetProduct n m) (hv : productWeight v ≤ D) :
    (∑ j : Jet n m D, jetWeight j * v.count (boundedLabel j)) = productWeight v := by
  induction v using Multiset.induction_on with
  | empty => simp [productWeight]
  | cons a v ih =>
    have hw : productWeight (a::ₘv) = labelWeight a + productWeight v := by simp [productWeight]
    rw [hw] at hv ⊢
    obtain ⟨i,rfl⟩ := label_covered a (by omega : labelWeight a ≤ D)
    simp only [Multiset.count_cons, Nat.mul_add, Finset.sum_add_distrib]
    simp [boundedLabel_inj.eq_iff, mul_ite, ih (by omega), boundedLabel_weight, add_comm]

abbrev BoundedProduct (n m D : ℕ) := {v : JetProduct n m // productWeight v ≤ D}

def jetCode {n m D : ℕ} (v : BoundedProduct n m D) : ↥(monomials n m D) := by
  let c (j : Jet n m D) : Fin (D+1) := ⟨v.val.count (boundedLabel j),
    Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans ((product_card_le _).trans v.property))⟩
  exact ⟨c, by simp [monomials, monomialWeight, c, weight_sum_count _ v.property, v.property]⟩

theorem jetCode_inj {n m D : ℕ} : Function.Injective (@jetCode n m D) := by
  intro v w he
  apply Subtype.ext
  apply Multiset.ext.mpr
  intro a
  by_cases ha : labelWeight a ≤ D
  · obtain ⟨j,rfl⟩ := label_covered a ha
    exact congrArg (fun q : ↥(monomials n m D) => (q.val j).val) he
  have h₁ : a ∉ v.val := fun h => ha ((member_weight_le h).trans v.property)
  have h₂ : a ∉ w.val := fun h => ha ((member_weight_le h).trans w.property)
  simp [Multiset.count_eq_zero.mpr h₁, Multiset.count_eq_zero.mpr h₂]

instance {n m D : ℕ} : Fintype (BoundedProduct n m D) := Fintype.ofInjective jetCode jetCode_inj

theorem product_card_bound (n m D : ℕ) :
    Fintype.card (BoundedProduct n m D) ≤ (monomials n m D).card := by
  simpa using Fintype.card_le_of_injective jetCode (@jetCode_inj n m D)

end PredictiveMemory.Upper
