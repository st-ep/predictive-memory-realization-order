import PredictiveMemory.LowerPulseInitial
import PredictiveMemory.LowerFamilyObservables

/-! For the concrete signed polynomial family, the actual lifted reading
coordinate is the first-coordinate derivative of its physical pulse flow. -/

noncomputable section
open Set Metric Filter MvPolynomial MeasureTheory
open scoped Topology NNReal
namespace PredictiveMemory.LowerFamily.PulseLift
open LowerPulse

def baseChart {n k : ℕ} (hk : 0<k) (ξ : Units n k) (b : Bool) :
    PulseChart (signedPulse ξ b) (1/2) (timeRadius n) (size n) :=
  boundedChart _ fun z hz => (pulse_bound hk ξ b z (by linarith)).trans
    (by unfold size; linarith [Nat.cast_nonneg (α:=ℝ) n])

def eFirst (n : ℕ) : Coord ℂ n := Pi.single 0 1

def scaleRead {n : ℕ} (z : Coord ℂ (extra n)) : ℂ := 1+z (ySlot (0:Fin (n+1)))

def seedRead {n : ℕ} (z : Coord ℂ n) : Coord ℂ (extra n) :=
  embed z 0

theorem seed_base {n : ℕ} (z : Coord ℂ n) : seedRead z ∘ xSlot = z := by
  funext i; simp [seedRead]

theorem seed_norm {n : ℕ} (z : Coord ℂ n) : ‖seedRead z‖ ≤ ‖z‖ := embed_norm le_rfl (by simp)

theorem first_mode_of_triangular {n : ℕ} (Q : Field n) (hQ : Triangular Q) (z : Coord ℂ n) :
    fderiv ℂ (fieldValue Q) z (eFirst n) = (aeval z (pderiv 0 (Q 0))) • eFirst n := by
  change fderiv ℂ (evalField Q) z _ = _
  rw [(hasFDeriv_field Q z).fderiv]; ext i
  simp only [ContinuousLinearMap.pi_apply,differential,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.proj_apply,eFirst,Pi.single_apply,Pi.smul_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
  by_cases h : i=0
  · simp [h]
  · simp [h,hQ i h]

theorem read_projection {n k : ℕ} (hk : 0<k) (ξ : Units n k) (s : Bool)
    (z : Coord ℂ (extra n)) {d : ℂ} (hd : ‖d‖ < timeRadius n) (hz : ‖z‖ < (1/2:ℝ)/2) :
    (baseChart hk ξ s).path (d,z ∘ xSlot) =
      fun i => (readChart hk ξ s).path (d,z) (xSlot i) := by
  let V := (readChart hk ξ s).path (d,z)
  let P : PathState (n+1) := fun i => V (xSlot i)
  apply polynomial_integral_unique (signedPulse ξ s) d (z ∘ xSlot)
  intro f hf i t
  rcases hf with rfl|hf
  · exact (baseChart hk ξ s).integral _ _ hd ((base_norm z).trans_lt hz) i t
  · rw [mem_singleton_iff.mp hf]
    have h := (readChart hk ξ s).integral _ _ hd hz (xSlot i) t
    simpa only [fieldValue,readField,xSlot,Fin.addCases_left,outer,aeval_rename,Function.comp_apply,pathAt,pathValue] using h

theorem read_pulse_derivative {n k : ℕ} (hk : 0<k) (ξ : Units n k) (s : Bool)
    (z : Coord ℂ (extra n)) {d : ℂ} (hd : ‖d‖ < timeRadius n) (hz : ‖z‖ < (1/2:ℝ)/2) :
    fderiv ℂ (fun x => (baseChart hk ξ s).flow (d,x)) (z ∘ xSlot) (scaleRead z • eFirst n) =
      scaleRead ((readChart hk ξ s).flow (d,z)) • eFirst n := by
  let C := readChart hk ξ s
  let V := C.path (d,z)
  let Y := (baseChart hk ξ s).path (d,z ∘ xSlot)
  let g := fun t => aeval (pathAt Y t) (pderiv 0 (signedPulse ξ s 0))
  let v := fun t => scaleRead (pathAt V t)
  have he := read_projection hk ξ s z hd hz
  have hy (t : ℝ) : pathAt Y t = pathAt V t ∘ xSlot := by rw [show Y = _ from he]; rfl
  have ht : Triangular (signedPulse ξ s) := (LieExpr.triangular ξ (.add .drift (.scale (sign s/8) .input)))
  have hvder (t : ℝ) (ht' : t ∈ Ico (0:ℝ) 1) : HasDerivWithinAt v (d*v t*g t) (Ici t) t := by
    have h := (hasDerivWithinAt_pi.mp (C.path_time_derivative hd hz ht')) (ySlot (0:Fin (n+1)))
    have h' := h.const_add 1
    dsimp only [v,g,scaleRead]; rw [hy]
    convert h' using 1
    change _ = d * aeval (pathAt V t) (readField (signedPulse ξ s) (ySlot (0:Fin (n+1))))
    simp [readField,ySlot,outer,aeval_rename,Fin.addCases_right, -Fin.natAdd_eq_addNat,mul_assoc]
  have hv0 : v 0 = scaleRead z := congrArg scaleRead (C.path_start hd hz)
  have hh := (baseChart hk ξ s).scalar_mode hd ((base_norm z).trans_lt hz) (eFirst n) v g
    ((continuous_const.add ((continuous_apply _).comp (continuous_pathAt V))).continuousOn) _ hv0
    (fun t _ => first_mode_of_triangular _ ht _) hvder
  simpa only [v,scaleRead,pathAt,pathValue,timeClip,projIcc_of_mem,show (1:ℝ) ∈ Icc 0 1 by simp] using hh

end PredictiveMemory.LowerFamily.PulseLift
