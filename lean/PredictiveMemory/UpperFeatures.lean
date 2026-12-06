import PredictiveMemory.UpperJetCount

/-! The finite space of coordinate observables and graded jet monomials on which
normalized vector fields act by universal truncated matrices. -/
noncomputable section
open Set Finset Metric
open scoped BigOperators Topology
namespace PredictiveMemory.Upper

def msum {α R : Type*} [AddCommMonoid R] (f : α → R) : Multiset α →+ R :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom f)

@[simp] theorem msum_singleton {α R : Type*} [AddCommMonoid R] (f : α → R) (a : α) :
    msum f {a} = f a := by simp [msum]

@[simp] theorem msum_cons {α R : Type*} [AddCommMonoid R] (f : α → R) (a : α) (l : Multiset α) :
    msum f (a ::ₘ l) = f a + msum f l := by simp [msum]

theorem msum_bind {α β R : Type*} [AddCommMonoid R] (f : β → R)
    (l : Multiset α) (g : α → Multiset β) :
    msum f (l.bind g) = msum (fun a => msum f (g a)) l := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons a l ih => simp [ih]

abbrev Feature (n m p : ℕ) := Fin n ⊕ BoundedProduct n m (2*p)

def grade {n m p : ℕ} : Feature n m p → ℕ
  | .inl _ => 0
  | .inr v => productWeight v.val + 1

def evalFeature {n m p : ℕ} (U : NormalizedUnit n m) : Feature n m p → CState n → ℂ
  | .inl b => fun z => z b
  | .inr v => evalProduct U v.val

theorem feature_holo {n m p : ℕ} (U : NormalizedUnit n m) (a : Feature n m p) :
    DifferentiableOn ℂ (evalFeature U a) (complexTube n (1/4)) := by
  cases a with
  | inl b => exact (differentiable_apply b).differentiableOn
  | inr v => exact evalProduct_holo U v.val

def capped {n m : ℕ} (p : ℕ) (v : JetProduct n m) : Multiset (Feature n m p) :=
  if h : productWeight v ≤ 2*p then {Sum.inr ⟨v,h⟩} else 0

def successors {n m p : ℕ} (j : Fin (m+1)) : Feature n m p → Multiset (Feature n m p)
  | .inl b => capped p {baseLabel j b}
  | .inr v => ∑i : Fin n, v.val.bind (fun a => capped p (growProduct j i v.val a))

theorem grade_le {n m p : ℕ} (c : Feature n m p) : grade c ≤ 2*p+1 := by
  cases c with
  | inl _ => simp [grade]
  | inr v => exact Nat.succ_le_succ v.property

theorem successor_grade {n m p : ℕ} (j : Fin (m+1)) {c s : Feature n m p}
    (hs : s ∈ successors j c) : grade s = grade c + 2 := by
  have cap {v : JetProduct n m} (h : s∈capped p v) : grade s = productWeight v+1 := by
    unfold capped at h
    split at h
    · obtain rfl := Multiset.mem_singleton.mp h
      rfl
    · simp at h
  cases c with
  | inl b =>
    simpa [grade, productWeight, labelWeight, baseLabel] using cap hs
  | inr v =>
    obtain ⟨i,_,hi⟩ := Multiset.mem_sum.mp hs
    obtain ⟨a,ha,h⟩ := Multiset.mem_bind.mp hi
    simpa [grade,grow_weight j i v.val a ha, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using cap h

theorem coordinate_derivAlong {n m : ℕ} (U : NormalizedUnit n m) (j : Fin (m+1)) (b : Fin n)
    (z : CState n) : derivAlong U j (fun z => z b) z = complexComponent U j b z := by
  have hD := (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin n => ℂ) b).hasFDerivAt (x:=z)
  have he : fderiv ℂ (fun z : CState n => z b) z = ContinuousLinearMap.proj b := hD.fderiv
  simp [derivAlong, he, basis, Pi.single_apply, mul_ite]

theorem feature_action {n m p : ℕ} (U : NormalizedUnit n m) (j : Fin (m+1))
    (c : Feature n m p) (hw : grade c+2 ≤ 2*p+1) {z : CState n} (hz : z∈complexTube n (1/4)) :
    derivAlong U j (evalFeature U c) z = msum (fun s => evalFeature U s z) (successors j c) := by
  have cap (v : JetProduct n m) (hv : productWeight v ≤ 2*p) :
      msum (fun s => evalFeature U s z) (capped p v) = evalProduct U v z := by
    simp [capped,hv,evalFeature]
  cases c with
  | inl b =>
    change derivAlong U j (fun z => z b) z = msum _ (capped p {baseLabel j b})
    rw [coordinate_derivAlong, cap]
    · simp [evalProduct,eval_baseLabel]
    · simp [productWeight,labelWeight,baseLabel,grade] at hw ⊢; omega
  | inr v =>
    change derivAlong U j (evalProduct U v.val) z = _
    rw [derivAlong_product U j v.val hz]
    simp only [successors,map_sum,msum_bind]
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro a ha
    apply Eq.symm (cap _ ?_)
    rw [grow_weight _ _ _ _ ha]
    simpa [grade] using hw

end PredictiveMemory.Upper
