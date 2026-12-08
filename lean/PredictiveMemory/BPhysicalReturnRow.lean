import PredictiveMemory.BPhysicalReturnModulations
import PredictiveMemory.BPhysicalRootDetector

/-! Each physical row operates its two filters continuously from startup,
including the time interval separating the two observed spans. -/
noncomputable section
open Real Set Finset
namespace PredictiveMemory.BPhysical

structure ReturnRow where
  rate : ℝ
  rate_mem : rate ∈ Set.Icc 1 2
  filter : Fin 2 → TubeFunction 2 1
  filter_rest : ∀ i, (filter i).val 0 = 0
  modulation : Bool → TubeFunction 4 (1/2)

namespace ReturnRow

def law (R : ReturnRow) (a : Bool) : TubeFunction 4 1 := (R.modulation a).widen (by norm_num)

def applyTo (R : ReturnRow) (C : Cascade) : Cascade := { C with
  rate := ![R.rate,R.rate,C.rate 2,C.rate 3,C.rate 4,C.rate 5]
  rate_mem := fun i => by fin_cases i <;> first | exact R.rate_mem | exact C.rate_mem _
  filter := R.filter
  filter_rest := R.filter_rest
  modW := R.law false
  modR := R.law true }

def state (R : ReturnRow) (u : Input 1) (t : ℝ) : State 4 :=
  ![addresses u t 0, addresses u t 1,
    Bilinear.response R.rate 0 (fun q => (R.filter 0).val (addresses u q)/8192) t,
    Bilinear.response R.rate 0 (fun q => (R.filter 1).val (addresses u q)/8192) t]

theorem source_eq (R : ReturnRow) (C : Cascade) (u : Input 1) (t : ℝ) :
    firstCoords (by decide : 4 ≤ 8) ((R.applyTo C).sourcePrefix u t) = R.state u t := by
  ext1 i; fin_cases i <;> rfl

theorem trajectory_eq (R : ReturnRow) (C : Cascade) (u : Input 1) {t : ℝ} (ht : 0 ≤ t) :
    firstCoords (by decide : 4 ≤ 8) ((R.applyTo C).trajectory u t) = R.state u t := by
  ext1 i
  fin_cases i
  · exact congrFun ((R.applyTo C).addresses_eq u ht) 0
  · exact congrFun ((R.applyTo C).addresses_eq u ht) 1
  · exact (R.applyTo C).filters_eq u ht 0
  · exact (R.applyTo C).filters_eq u ht 1

private def blank (R : ReturnRow) : Cascade := by
  let z := (TubeFunction.zero 2).widen (show (0:ℝ) ≤ 1 by norm_num)
  exact {
    rate := fun _ => R.rate
    rate_mem := fun _ => R.rate_mem
    filter := R.filter
    filter_rest := R.filter_rest
    modW := R.law false
    modR := R.law true
    enter := z
    enter_rest := rfl
    closeW := z
    closeWInput := z
    openR := z
    closeR := z
    closeRInput := z }

theorem state_mem (R : ReturnRow) (u : Input 1) {t : ℝ} (ht : 0 ≤ t) : R.state u t ∈ cube 4 := by
  let E := R.applyTo R.blank
  let X := E.trajectory u
  have H := E.unit.invariant u X ⟨t,ht⟩ (by rw [show X 0=0 from E.unit.initial ..]; exact zero_mem_cube _)
    (E.unit.solves _ _ _ _)
  rw [←R.trajectory_eq R.blank u ht]
  exact fun i => H (i.castLE (by decide))

def multiplier (R : ReturnRow) (u : Input 1) (l r : Bool → ℝ) :=
  ReturnModulation.multiplier R.law (R.state u) l r

theorem bound (R : ReturnRow) (u : Input 1) (l r : Bool → ℝ)
    (hl : ∀ a, 0 ≤ l a) (hr : ∀ a, l a ≤ r a) :
    |R.multiplier u l r| ≤ exp ((r false-l false+(r true-l true))/8192) := by
  have h := ReturnModulation.raw_bound (fun _ : Unit => (1:ℝ)) (fun _ => R.law)
    (R.state u) l r hr (fun a _ ht => R.state_mem u ((hl a).trans ht.1))
  simpa [multiplier] using h

end ReturnRow

namespace ReturnRows

structure Table where
  Terms : Type
  [finite : Fintype Terms]
  weight : Terms → ℝ
  row : Terms → ReturnRow

attribute [instance] Table.finite

def Table.mass (P : Table) := ∑ i, |P.weight i|
def Table.eval (P : Table) (u : Input 1) (l r : Bool → ℝ) :=
  ∑ i, P.weight i*(P.row i).multiplier u l r

theorem Table.bound (P : Table) (u : Input 1) (l r : Bool → ℝ) (hl : ∀ a, 0 ≤ l a)
    (hr : ∀ a, l a ≤ r a) :
    |P.eval u l r| ≤ P.mass*exp ((r false-l false+(r true-l true))/8192) := by
  unfold Table.eval Table.mass
  apply (abs_sum_le_sum_abs ..).trans
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((P.row i).bound u l r hl hr) (abs_nonneg _)

end ReturnRows
end PredictiveMemory.BPhysical
