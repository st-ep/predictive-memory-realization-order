import PredictiveMemory.UpperJets
import PredictiveMemory.UpperChain

/-! Universal symbols for commutative field-jet products and left vector-field action. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace PredictiveMemory.Upper

abbrev JetLabel (n m : ℕ) := Fin n × Fin (m+1) × Multiset (Fin n)
abbrev JetProduct (n m : ℕ) := Multiset (JetLabel n m)

def labelWeight {n m : ℕ} (a : JetLabel n m) := 1+a.2.2.card

def productWeight {n m : ℕ} (v : JetProduct n m) := (v.map labelWeight).sum

def baseLabel {n m : ℕ} (j : Fin (m+1)) (b : Fin n) : JetLabel n m := ⟨b,j,0⟩

def rise {n m : ℕ} (i : Fin n) (a : JetLabel n m) : JetLabel n m := ⟨a.1,a.2.1,i ::ₘ a.2.2⟩

def evalLabel {n m : ℕ} (U : NormalizedUnit n m) (a : JetLabel n m) : CState n → ℂ :=
  mixedDeriv a.2.2 (complexComponent U a.2.1 a.1)

def evalProduct {n m : ℕ} (U : NormalizedUnit n m) (v : JetProduct n m) (z : CState n) : ℂ :=
  (v.map (fun a => evalLabel U a z)).prod

theorem evalLabel_holo {n m : ℕ} (U : NormalizedUnit n m) (a : JetLabel n m) :
    DifferentiableOn ℂ (evalLabel U a) (complexTube n (1/4)) :=
  listDeriv_holo (complexTube_open _ _) ((complexComponent_spec U _ _).1.mono
    (complexTube_in_model le_rfl)) _

theorem evalProduct_holo {n m : ℕ} (U : NormalizedUnit n m) (v : JetProduct n m) :
    DifferentiableOn ℂ (evalProduct U v) (complexTube n (1/4)) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  exact (HasFDerivAt.multiset_prod fun a _ => ((evalLabel_holo U a).differentiableAt
    ((complexTube_open _ _).mem_nhds hz)).hasFDerivAt).differentiableAt

theorem eval_baseLabel {n m : ℕ} (U : NormalizedUnit n m) (j : Fin (m+1)) (b : Fin n)
    (z : CState n) : evalLabel U (baseLabel j b) z = complexComponent U j b z := by
  simp [evalLabel, baseLabel, mixedDeriv, listDeriv]

theorem eval_rise {n m : ℕ} (U : NormalizedUnit n m) (i : Fin n) (a : JetLabel n m) :
    EqOn (evalLabel U (rise i a)) (coordDeriv i (evalLabel U a)) (complexTube n (1/4)) :=
  mixedDeriv_cons (complexTube_open _ _) ((complexComponent_spec U _ _).1.mono
    (complexTube_in_model le_rfl)) _ _

/-- Differentiate the selected factor and multiply by the i-th vector-field component. -/
def growProduct {n m : ℕ} (j : Fin (m+1)) (i : Fin n) (v : JetProduct n m) (a : JetLabel n m) :
    JetProduct n m := baseLabel j i ::ₘ rise i a ::ₘ v.erase a

theorem grow_weight {n m : ℕ} (j : Fin (m+1)) (i : Fin n) (v : JetProduct n m)
    (a : JetLabel n m) (ha : a∈v) : productWeight (growProduct j i v a) = productWeight v + 2 := by
  have he := congrArg productWeight (Multiset.cons_erase ha)
  simp [productWeight] at he
  simp [productWeight, growProduct, labelWeight, baseLabel, rise] at he ⊢
  omega

/-- Leibniz' formula on the actual complex jet extensions. Each occurrence of
a repeated jet is counted, so these coefficients are universal natural numbers. -/
theorem derivAlong_product {n m : ℕ} (U : NormalizedUnit n m) (j : Fin (m+1))
    (v : JetProduct n m) {z : CState n} (hz : z∈complexTube n (1/4)) :
    derivAlong U j (evalProduct U v) z =
      ∑ i, (v.map (fun a => evalProduct U (growProduct j i v a) z)).sum := by
  unfold derivAlong
  apply Finset.sum_congr rfl
  intro i _
  let L : (CState n →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ (basis i)
  let F := fun a : JetLabel n m => ((v.erase a).map (fun a => evalLabel U a z)).prod • fderiv ℂ (evalLabel U a) z
  have hd : fderiv ℂ (evalProduct U v) z = (v.map F).sum :=
    fderiv_multiset_prod (fun a _ => (evalLabel_holo U a).differentiableAt
      ((complexTube_open _ _).mem_nhds hz))
  have he := congrArg L hd
  rw [map_multiset_sum] at he
  change fderiv ℂ (evalProduct U v) z (basis i) = _ at he
  rw [he, ←Multiset.sum_map_mul_left]
  apply congrArg Multiset.sum
  simp only [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro a _
  simp [L, F, Function.comp_apply, growProduct, evalProduct, eval_baseLabel,
    (eval_rise U i a hz), coordDeriv, mul_comm]

end PredictiveMemory.Upper
