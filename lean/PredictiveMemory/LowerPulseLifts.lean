import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic

/-! Writing and reading observables on variationally lifted trajectories. -/

noncomputable section
open Set
namespace PredictiveMemory.LowerPulse

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

def writeBracket (Q V : E → E) (x : E) : E :=
  fderiv 𝕜 V x (Q x) - fderiv 𝕜 Q x (V x)

def readAction (l : E →L[𝕜] 𝕜) (e : E) (Q : E → E) (p : E → 𝕜) (x : E) : 𝕜 :=
  fderiv 𝕜 p x (Q x) + l (fderiv 𝕜 Q x e) * p x

/-- Along one pulse, the derivative of the transported writing observable is
precisely the transported Lie bracket. Z obeys the inverse variational equation. -/
theorem write_lift {Q V : E → E} {x : 𝕜 → E} {Z : 𝕜 → E →L[𝕜] E} {t : 𝕜}
    (hx : HasDerivAt x (Q (x t)) t)
    (hZ : HasDerivAt Z (-(Z t).comp (fderiv 𝕜 Q (x t))) t)
    (hV : DifferentiableAt 𝕜 V (x t)) :
    HasDerivAt (fun s => Z s (V (x s))) (Z t (writeBracket (𝕜:=𝕜) Q V (x t))) t := by
  have h := hZ.clm_apply (hV.hasFDerivAt.comp_hasDerivAt t hx)
  convert h using 1
  simp only [writeBracket,map_sub,ContinuousLinearMap.neg_apply,ContinuousLinearMap.comp_apply]
  abel

/-- For the first-coordinate variational solution v, its product with an
observable p differentiates by the first-coordinate reading action. -/
theorem read_lift {Q : E → E} {p : E → 𝕜} (l : E →L[𝕜] 𝕜) (e : E)
    {x : 𝕜 → E} {v : 𝕜 → 𝕜} {t : 𝕜} (hx : HasDerivAt x (Q (x t)) t)
    (hv : HasDerivAt v (v t * l (fderiv 𝕜 Q (x t) e)) t)
    (hp : DifferentiableAt 𝕜 p (x t)) :
    HasDerivAt (fun s => v s * p (x s)) (v t * readAction l e Q p (x t)) t := by
  have h := hv.mul (hp.hasFDerivAt.comp_hasDerivAt t hx)
  convert h using 1
  simp only [readAction,Function.comp_apply]
  ring

/-- Applying a list of linear-jet selectors to the reading observable at the origin
produces the product of their signs, including the empty word. -/
theorem iterated_read_at_rest {ι : Type*} (l : E →L[𝕜] 𝕜) (e : E)
    (U : ι → E → E) (sign : ι → 𝕜) (h0 : ∀ i, U i 0 = 0)
    (hjet : ∀ i, l (fderiv 𝕜 (U i) 0 e) = sign i)
    (indices : List ι) (p : E → 𝕜) :
    (indices.foldr (fun i f => readAction l e (U i) f) p) 0 =
      (indices.map sign).prod * p 0 := by
  induction indices with
  | nil => simp
  | cons i rest ih => simp [readAction,h0,hjet,ih,mul_assoc]

/-- The writing list acts on a first-coordinate vector by the product of
the negative signs. Only the selector value and its Jacobian at rest enter. -/
theorem iterated_write_at_rest {ι : Type*} (e : E) (U : ι → E → E) (sign : ι → 𝕜)
    (h0 : ∀ i, U i 0 = 0) (hjet : ∀ i, fderiv 𝕜 (U i) 0 e = sign i • e)
    (indices : List ι) (V : E → E) (b : 𝕜) (hV : V 0 = b • e) :
    (indices.foldr (fun i f => writeBracket (𝕜:=𝕜) (U i) f) V) 0 =
      ((indices.map (fun i => -sign i)).prod*b) • e := by
  induction indices with
  | nil => simpa using hV
  | cons i rest ih =>
    simp [writeBracket,h0,ih,hjet,smul_smul,mul_comm,mul_left_comm]

end PredictiveMemory.LowerPulse
