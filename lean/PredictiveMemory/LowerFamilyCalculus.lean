import PredictiveMemory.LowerFamilyWords
import PredictiveMemory.LowerFamilyCharacters
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Evaluation of the polynomial bracket and reading derivation agrees with the
Fréchet derivative on the actual state space, for both real and complex states. -/
noncomputable section
open scoped BigOperators
open Finset MvPolynomial
namespace PredictiveMemory.LowerFamily

variable {𝕂 : Type*} [RCLike 𝕂]

abbrev Coord (𝕂 : Type*) (n : ℕ) := Fin (n+1) → 𝕂

def evalField {n : ℕ} (V : Field n) (z : Coord 𝕂 n) : Coord 𝕂 n := fun i => aeval z (V i)

def differential {n : ℕ} (p : Poly n) (z : Coord 𝕂 n) : Coord 𝕂 n →L[𝕂] 𝕂 :=
  ∑ j, aeval z (pderiv j p) • ContinuousLinearMap.proj j

private theorem differential_apply {n : ℕ} (p : Poly n) (z v : Coord 𝕂 n) :
    differential p z v = ∑ j, aeval z (pderiv j p) * v j := by simp [differential,ContinuousLinearMap.sum_apply]

theorem hasFDeriv_poly {n : ℕ} (p : Poly n) (z : Coord 𝕂 n) : HasFDerivAt (fun y : Coord 𝕂 n => aeval y p) (differential p z) z := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have e : differential (C c) z = 0 := by ext v; simp [differential_apply]
    rw [e]; simpa using hasFDerivAt_const (𝕜:=𝕂) (algebraMap ℝ 𝕂 c) z
  | add p q hp hq =>
    convert hp.add hq using 1
    · funext y; simp
    · ext v; simp [differential_apply,add_mul,Finset.sum_add_distrib]
  | mul_X p i hp =>
    convert hp.mul (hasFDerivAt_apply (𝕜:=𝕂) i z) using 1
    · funext y; simp
    · ext v
      simp [differential_apply,pderiv_X,Pi.single_apply,apply_ite (aeval z),mul_ite,mul_add,
        Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm,mul_comm]

theorem fderiv_poly {n : ℕ} (p : Poly n) (z v : Coord 𝕂 n) :
    fderiv 𝕂 (fun y : Coord 𝕂 n => aeval y p) z v = ∑ j, aeval z (pderiv j p) * v j := by
  rw [(hasFDeriv_poly p z).fderiv,differential_apply]

theorem hasFDeriv_field {n : ℕ} (V : Field n) (z : Coord 𝕂 n) :
    HasFDerivAt (evalField V) (ContinuousLinearMap.pi (fun i => differential (V i) z)) z :=
  hasFDerivAt_pi.mpr fun i => hasFDeriv_poly (V i) z

theorem eval_bracket {n : ℕ} (V W : Field n) (z : Coord 𝕂 n) : evalField (bracket V W) z =
    fderiv 𝕂 (evalField W) z (evalField V z) - fderiv 𝕂 (evalField V) z (evalField W z) := by
  rw [(hasFDeriv_field W z).fderiv,(hasFDeriv_field V z).fderiv]
  ext1 i; simp [evalField, bracket, differential_apply,mul_comm]

theorem eval_readStep {n : ℕ} (V : Field n) (p : Poly n) (z : Coord 𝕂 n) : aeval z (readStep V p) =
    fderiv 𝕂 (fun y : Coord 𝕂 n => aeval y p) z (evalField V z) +
    (fderiv 𝕂 (evalField V) z (Pi.single 0 1)) 0 * aeval z p := by
  rw [fderiv_poly,(hasFDeriv_field V z).fderiv]
  simp [readStep,evalField,differential_apply,Pi.single_apply,mul_comm]

theorem evalA_complex {n : ℕ} (z : Coord ℂ n) (j : Fin (n+1)) : evalField (A n) z j = -(rate j : ℂ)*z j := by
  simp [evalField,A]

theorem evalB_complex {n k : ℕ} (ξ : Units n k) (z : Coord ℂ n) (j : Fin (n+1)) :
    evalField (B ξ) z j = 1/8 + if j=0 then polynomial ξ z else 0 := by
  simp only [evalField,B,Pi.add_apply,Finset.sum_apply,map_add,map_sum,atom,apply_ite (aeval z),aeval_monomial,
    Finsupp.prod_zero_index, mul_one, map_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  by_cases h : j=0 <;> simp [h,polynomial,mono,exponent,Finset.mul_sum,mul_assoc]

end PredictiveMemory.LowerFamily
