import PredictiveMemory.LowerFamilyLiftAlgebra
import PredictiveMemory.LowerFamilyCalculus
import PredictiveMemory.LowerPulseWords

/-! Concrete polynomial pulse charts for `(x, inverse-Jacobian row)` and for `(x,v)`.
The auxiliary coordinates are centered so all near-origin tests share a bounded chart. -/
noncomputable section
open Finset MvPolynomial
namespace PredictiveMemory.LowerFamily

namespace PulseLift

abbrev extra (n : ℕ) := n+1+n
abbrev xSlot {n : ℕ} (i : Fin (n+1)) : Fin (extra n+1) := i.castAdd (n+1)
abbrev ySlot {n : ℕ} (i : Fin (n+1)) : Fin (extra n+1) := Fin.natAdd (n+1) i

def outer {n : ℕ} : Poly n →ₐ[ℝ] Poly (extra n) := rename xSlot

def row {n : ℕ} (baseRow : State (n+1)) (i : Fin (n+1)) : Poly (extra n) := C (baseRow i) + X (ySlot i)

def writeField {n : ℕ} (baseRow : State (n+1)) (Q : Field n) : Field (extra n) :=
  Fin.addCases (m:=n+1) (n:=n+1) (fun i => outer (Q i)) (fun j => -(∑ i, row baseRow i * outer (pderiv j (Q i))))

def readField {n : ℕ} (Q : Field n) : Field (extra n) :=
  Fin.addCases (m:=n+1) (n:=n+1) (fun i => outer (Q i)) (fun j => if j=0 then (1+X (ySlot j)) * outer (pderiv 0 (Q 0)) else 0)

def writeObs {n : ℕ} (baseRow : State (n+1)) (V : Field n) : Poly (extra n) := ∑ i, row baseRow i * outer (V i)

def readObs {n : ℕ} (p : Poly n) : Poly (extra n) := (1+X (ySlot (0 : Fin (n+1)))) * outer p

private theorem deriv_X {n : ℕ} (V : Field n) (i : Fin (n+1)) : D n V (X i) = V i := mkDerivation_X ℝ V i

private theorem d_outer {n : ℕ} (Q : Field n) (F : Field (extra n))
    (h : ∀ i, F (xSlot i) = outer (Q i)) (p : Poly n) : D _ F (outer p) = outer (D _ Q p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [outer,derivation_C]
  | add p q hp hq => simp [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,Derivation.leibniz,smul_eq_mul,deriv_X,hp]; unfold outer
                    rw [rename_X,deriv_X,h]; simp [outer]

theorem write_step {n : ℕ} (baseRow : State (n+1)) (Q V : Field n) :
    D _ (writeField baseRow Q) (writeObs baseRow V) = writeObs baseRow (writeOp Q V) := by
  have hx := d_outer Q (writeField baseRow Q) (fun i => by simp [writeField,xSlot])
  have hy (i : Fin (n+1)) : D _ (writeField baseRow Q) (row baseRow i) = -(∑ j, row baseRow j * outer (pderiv i (Q j))) := by
    simp [row,map_add,derivation_C,deriv_X,writeField,ySlot,Fin.addCases_right, -Fin.natAdd_eq_addNat]
  unfold writeObs; simp only [map_sum,Derivation.leibniz,smul_eq_mul,hx,hy]
  change _ = ∑ i, row baseRow i * outer (bracket Q V i)
  simp only [bracket_apply,D_apply,map_sub,map_sum,map_mul,mul_sub,mul_neg,mul_sum,sum_add_distrib,sum_sub_distrib,sum_neg_distrib]
  rw [Finset.sum_comm (f:=fun i j => outer (V i) * (row baseRow j * outer (pderiv i (Q j))))]
  simp only [mul_left_comm,sub_eq_add_neg]

theorem read_step {n : ℕ} (Q : Field n) (p : Poly n) : D _ (readField Q) (readObs p) = readObs (readOp Q p) := by
  have hx := d_outer Q (readField Q) (fun i => by simp [readField,xSlot])
  have hy : D _ (readField Q) (1+X (ySlot (0 : Fin (n+1)))) = (1+X (ySlot (0 : Fin (n+1))))*outer (pderiv 0 (Q 0)) := by
    simp [map_add,deriv_X,readField,ySlot,Fin.addCases_right, -Fin.natAdd_eq_addNat]
  unfold readObs; rw [Derivation.leibniz,hx,hy]
  change _ = _ * outer (readStep Q p)
  simp [readStep,D_apply,map_sum,mul_add,smul_eq_mul]; ring

private theorem pulse_derivative {m : ℕ} (F : Field m) (p : Poly m) :
    (fun z : Coord ℂ m => fderiv ℂ (fun x : Coord ℂ m => aeval x p) z (LowerPulse.fieldValue F z)) =
      fun z => aeval z (D _ F p) := by
  funext z; rw [fderiv_poly,D_apply]; simp [LowerPulse.fieldValue, mul_comm]

/-- Actual mixed pulse words operate by the transported bracket on the row observable. -/
theorem write_word {n k : ℕ} (ξ : Units n k) (baseRow : State (n+1)) (w : List Bool) (V : Field n) (z : Coord ℂ (extra n)) :
    LowerPulse.lieWord (fun s => writeField baseRow (signedPulse ξ s)) w (fun y => aeval y (writeObs baseRow V)) z =
      aeval z (writeObs baseRow (LieExpr.wordValue (fun s => writeOp (signedPulse ξ s)) w.reverse V)) := by
  induction w generalizing V with
  | nil => simp [LowerPulse.lieWord,LieExpr.wordValue]
  | cons h w ih => rw [LowerPulse.lieWord,pulse_derivative,write_step,ih]; simp [LieExpr.wordValue,Module.End.mul_apply]

/-- Actual mixed pulse words operate by `D_Q+∂₁Q¹` on the scalar read observable. -/
theorem read_word {n k : ℕ} (ξ : Units n k) (w : List Bool) (p : Poly n) (z : Coord ℂ (extra n)) :
    LowerPulse.lieWord (fun s => readField (signedPulse ξ s)) w (fun y => aeval y (readObs p)) z =
      aeval z (readObs (LieExpr.wordValue (fun s => readOp (signedPulse ξ s)) w.reverse p)) := by
  induction w generalizing p with
  | nil => simp [LowerPulse.lieWord,LieExpr.wordValue]
  | cons h w ih => rw [LowerPulse.lieWord,pulse_derivative,read_step,ih]; simp [LieExpr.wordValue,Module.End.mul_apply]

end PulseLift
end PredictiveMemory.LowerFamily
