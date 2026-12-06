import PredictiveMemory.UpperWords
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Mixed complex derivatives indexed by unordered derivative coordinates.
The holomorphic extensions supplied by the model need only be differentiable. -/

noncomputable section
open Set Metric Filter
open scoped Topology
namespace PredictiveMemory.Upper

def coordDeriv {n : ℕ} (i : Fin n) (f : CState n → ℂ) : CState n → ℂ :=
  fun z => fderiv ℂ f z (basis i)

theorem coordDeriv_holo {n : ℕ} {S : Set (CState n)} (hS : IsOpen S)
    {f : CState n → ℂ} (hf : DifferentiableOn ℂ f S) (i : Fin n) :
    DifferentiableOn ℂ (coordDeriv i f) S := by
  intro z hz
  have hcont := hf.continuousOn.continuousAt (hS.mem_nhds hz)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hS.mem_nhds hz) (hcont (ball_mem_nhds (f z) zero_lt_one)))
  have hsub : ball z r ⊆ S := fun y hy => (hs hy).1
  have hb (w : CState n) (hw : w∈ball z r) : ‖f w‖ ≤ ‖f z‖+1 := by
    have hnorm := norm_add_le (f w-f z) (f z)
    rw [sub_add_cancel] at hnorm
    have d : dist (f w) (f z) < 1 := (hs hw).2
    rw [dist_eq_norm] at d
    linarith
  exact ((holo_direction isOpen_ball (hf.mono hsub) hb _ (norm_basis i)).differentiableAt
    (ball_mem_nhds z hr)).differentiableWithinAt

theorem jacobian_holo {n : ℕ} {S : Set (CState n)} (hS : IsOpen S)
    {f : CState n → ℂ} (hf : DifferentiableOn ℂ f S) : DifferentiableOn ℂ (fderiv ℂ f) S := by
  let P (i : Fin n) : CState n →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have he (L : CState n →L[ℂ] ℂ) : L = ∑ i, L (basis i) • P i := by
    ext v
    have hv : v = ∑ i, v i • basis i := by
      ext i
      simp [basis, Pi.single_apply, mul_ite]
    conv_lhs => rw [hv]
    simp [map_sum, P, mul_comm]
  apply (DifferentiableOn.fun_sum (fun i _ => (coordDeriv_holo hS hf i).smul
    (differentiableOn_const (c:=P i)))).congr
  exact fun z _ => he _

theorem coordDeriv_comm {n : ℕ} {S : Set (CState n)} (hS : IsOpen S)
    {f : CState n → ℂ} (hf : DifferentiableOn ℂ f S) (i j : Fin n) :
    EqOn (coordDeriv i (coordDeriv j f)) (coordDeriv j (coordDeriv i f)) S := by
  intro z hz
  have hj := (jacobian_holo hS hf).differentiableAt (hS.mem_nhds hz)
  have he (i j : Fin n) : coordDeriv i (coordDeriv j f) z =
      fderiv ℂ (fderiv ℂ f) z (basis i) (basis j) := by
    let L := ContinuousLinearMap.apply ℂ ℂ (basis j)
    have hD := L.hasFDerivAt.comp z hj.hasFDerivAt
    exact congrArg (fun M : CState n →L[ℂ] ℂ => M (basis i)) hD.fderiv
  rw [he,he]
  apply second_derivative_symmetric_of_eventually (f:=f) _ hj.hasFDerivAt
  filter_upwards [hS.mem_nhds hz] with y hy
  exact (hf.differentiableAt (hS.mem_nhds hy)).hasFDerivAt

def listDeriv {n : ℕ} : List (Fin n) → (CState n → ℂ) → CState n → ℂ
  | [], f => f
  | i::l, f => coordDeriv i (listDeriv l f)

theorem listDeriv_holo {n : ℕ} {S : Set (CState n)} (hS : IsOpen S)
    {f : CState n → ℂ} (hf : DifferentiableOn ℂ f S) (l : List (Fin n)) :
    DifferentiableOn ℂ (listDeriv l f) S := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact coordDeriv_holo hS ih i

theorem listDeriv_perm {n : ℕ} {S : Set (CState n)} (hS : IsOpen S)
    {f : CState n → ℂ} (hf : DifferentiableOn ℂ f S) {l l' : List (Fin n)}
    (h : l.Perm l') : EqOn (listDeriv l f) (listDeriv l' f) S := by
  induction h with
  | nil => exact fun _ _ => rfl
  | cons i h ih =>
    intro z hz
    have he : _ =ᶠ[𝓝 z] _ := Filter.mem_of_superset (hS.mem_nhds hz) (fun _ hy => ih hy)
    exact congrArg (fun L : CState n →L[ℂ] ℂ => L (basis i)) he.fderiv_eq
  | swap i j l => exact coordDeriv_comm hS (listDeriv_holo hS hf l) j i
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def mixedDeriv {n : ℕ} (β : Multiset (Fin n)) (f : CState n → ℂ) := listDeriv β.toList f

/-- Adding one differentiated coordinate to a jet is independent of derivative order. -/
theorem mixedDeriv_cons {n : ℕ} {S : Set (CState n)} (hS : IsOpen S)
    {f : CState n → ℂ} (hf : DifferentiableOn ℂ f S) (i : Fin n) (β : Multiset (Fin n)) :
    EqOn (mixedDeriv (i::ₘβ) f) (coordDeriv i (mixedDeriv β f)) S := by
  apply listDeriv_perm hS hf (l':=i::β.toList)
  apply Multiset.coe_eq_coe.mp
  rw [Multiset.coe_toList, ← Multiset.cons_coe, Multiset.coe_toList]

end PredictiveMemory.Upper
