import PredictiveMemory.LowerFamilyFlow
import PredictiveMemory.ReadoutScaling

/-! Padding a population by independent coordinates with equation `x' = -x`.
The contraction estimate is for any two finite-horizon solutions. -/

noncomputable section
open Set MeasureTheory Real
open scoped NNReal BigOperators
namespace PredictiveMemory.StatePadding

private def tail {n : ℕ} {α : Type*} (x : Fin (n+1) → α) : Fin n → α := fun i => x i.succ

private theorem tail_cube {n : ℕ} {x : State (n+1)} (hx : x ∈ cube _) :
    tail x ∈ cube n := fun i => hx i.succ

private theorem tail_holo {n : ℕ} {f : State n → ℝ} (hf : HasNormalizedExtension f) :
    HasNormalizedExtension (fun x : State (n+1) => f (tail x)) := by
  obtain ⟨F, hF, hb, hr⟩ := hf
  have hmap : MapsTo (tail (α := ℂ)) (tube (n+1)) (tube n) := by
    rintro z ⟨x, hx, hz⟩
    exact ⟨tail x, tail_cube hx, fun i => hz i.succ⟩
  have hd : Differentiable ℂ (tail (n := n) (α := ℂ)) := by unfold tail; fun_prop
  exact ⟨F ∘ tail, hF.comp hd.differentiableOn hmap, fun z hz => hb _ (hmap hz),
    fun x hx => hr _ (tail_cube hx)⟩

def law {n m : ℕ} (U : UnitLaw n m) : UnitLaw (n+1) m where
  drift x := Fin.cons (-x 0) (U.drift (tail x))
  actuator j x := Fin.cons 0 (U.actuator j (tail x))
  readout x := U.readout (tail x)

@[simp] private theorem field_zero {n m} (U : UnitLaw n m) (x : State (n+1)) (v : Control m) :
    (law U).field x v 0 = -x 0 := by simp [law, UnitLaw.field]

@[simp] private theorem field_succ {n m} (U : UnitLaw n m) (x : State (n+1)) (v : Control m)
    (i : Fin n) : (law U).field x v i.succ = U.field (tail x) v i := by
  simp [law, UnitLaw.field]

private theorem tail_solves {n m} {U : UnitLaw n m} {u : Input m}
    {x : ℝ → State (n+1)} {T : ℝ≥0} (hx : SolvesThrough (law U).field u x T) :
    SolvesThrough U.field u (fun b => tail (x b)) T := by
  intro t ht
  obtain ⟨hI, he⟩ := hx t ht
  have hi (i : Fin n) := hI.eval i.succ
  simp only [field_succ] at hi
  refine ⟨Integrable.of_eval hi, ?_⟩
  ext i
  have h := congrFun he i.succ
  simpa only [tail, Pi.add_apply, eval_integral (fun j => hI.eval j), eval_integral hi,
    field_succ] using h

private theorem head_eq {n m} {U : UnitLaw n m} {u : Input m}
    {x : ℝ → State (n+1)} {T : ℝ≥0} (hx : SolvesThrough (law U).field u x T)
    {b : ℝ} (hb : b ∈ Icc (0:ℝ) T) : x b 0 = exp (-b) * x 0 0 := by
  simpa [Bilinear.response] using (LowerFamily.response_of_solves hx 0 1).2 b hb

private def path {n m} (U : NormalizedUnit n m) (x : State (n+1)) (hx : x ∈ cube _)
    (u : Input m) (b : ℝ) : State (n+1) :=
  Fin.cons (exp (-b) * x 0) (U.trajectory (tail x) (tail_cube hx) u b)

private theorem path_solves {n m} (U : NormalizedUnit n m) (x : State (n+1)) (hx : x ∈ cube _)
    (u : Input m) : Solves (law U.toUnitLaw).field u (path U x hx u) := by
  intro T t ht
  let y := U.trajectory (tail x) (tail_cube hx) u
  have htail (s) : tail (path U x hx u s) = y s := by rfl
  obtain ⟨hI, he⟩ := U.solves (tail x) (tail_cube hx) u T t ht
  have hi (j : Fin (n+1)) : IntegrableOn
      (fun s => (law U.toUnitLaw).field (path U x hx u s) ((inputRep u).val s) j) (Icc 0 t) := by
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [field_zero, path, Fin.cons_zero]
      exact (by fun_prop : Continuous (fun s : ℝ => -(exp (-s) * x 0))).continuousOn.integrableOn_Icc
    · simpa only [field_succ, htail, y] using hI.eval i
  refine ⟨Integrable.of_eval hi, ?_⟩
  ext j
  rw [Pi.add_apply, eval_integral hi]
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [field_zero, path, Fin.cons_zero, neg_zero, exp_zero, one_mul,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
    simpa [Bilinear.response] using Bilinear.response_integral 1 (x 0)
      (f := fun _ => 0) (t := t) intervalIntegrable_const
  · simp only [field_succ, path, Fin.cons_succ]
    simpa only [y, Pi.add_apply, eval_integral (fun i => hI.eval i)] using congrFun he i

private theorem euclidean_split {n : ℕ} (x y : State (n+1)) :
    euclideanDist x y ^ 2 = (x 0-y 0)^2 + euclideanDist (tail x) (tail y)^2 := by
  simp only [euclideanDist, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  rw [Fin.sum_univ_succ]; rfl

private theorem contracts {n m} (U : NormalizedUnit n m) (u : Input m)
    (x y : ℝ → State (n+1)) (s t : ℝ≥0) (hst : s ≤ t)
    (hx₀ : x 0 ∈ cube _) (hy₀ : y 0 ∈ cube _)
    (hx : SolvesThrough (law U.toUnitLaw).field u x t)
    (hy : SolvesThrough (law U.toUnitLaw).field u y t) :
    euclideanDist (x t) (y t) ≤ exp (-((t:ℝ)-s)/2) * euclideanDist (x s) (y s) := by
  let c := exp (-((t:ℝ)-s)/2)
  have hc : 0 ≤ c := (exp_pos _).le
  have hold := U.contracts u (fun s => tail (x s)) (fun s => tail (y s)) s t hst
    (tail_cube hx₀) (tail_cube hy₀) (tail_solves hx) (tail_solves hy)
  have hhead : |x t 0-y t 0| ≤ c * |x s 0-y s 0| := by
    have exp_split : exp (-(t:ℝ)) = exp (-((t:ℝ)-s)) * exp (-(s:ℝ)) := by
      rw [← exp_add]; congr 1; ring
    rw [head_eq (b := (t:ℝ)) (n := n) hx ⟨t.2, le_rfl⟩, head_eq (b := (t:ℝ)) (n := n) hy ⟨t.2, le_rfl⟩,
      head_eq (b := (s:ℝ)) (n := n) hx ⟨s.2, hst⟩, head_eq (b := (s:ℝ)) (n := n) hy ⟨s.2, hst⟩, exp_split, ← mul_sub, ← mul_sub]
    simp only [abs_mul, abs_of_pos (exp_pos _), mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply exp_le_exp.mpr
    have : (s:ℝ) ≤ t := hst
    linarith
  have hh := pow_le_pow_left₀ (abs_nonneg _) hhead 2
  rw [mul_pow, sq_abs, sq_abs] at hh
  have hl := pow_le_pow_left₀ (Real.sqrt_nonneg _) hold 2
  change _ ≤ (c * _)^2 at hl
  rw [mul_pow] at hl
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hc (Real.sqrt_nonneg _))).mp
  change euclideanDist (x t) (y t)^2 ≤ (c * euclideanDist (x s) (y s))^2
  rw [mul_pow, euclidean_split, euclidean_split, mul_add]
  exact add_le_add hh hl

def unit {n m} (U : NormalizedUnit n m) : NormalizedUnit (n+1) m where
  toUnitLaw := law U.toUnitLaw
  drift_holo := by
    intro i
    refine Fin.cases ?_ (fun j => tail_holo (U.drift_holo j)) i
    refine ⟨fun z => -z 0, (by fun_prop : Differentiable ℂ _).differentiableOn, ?_, ?_⟩
    · rintro z ⟨x, hx, h⟩
      have hb := norm_add_le (z 0 - (x 0 : ℂ)) (x 0 : ℂ)
      rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at hb
      rw [norm_neg]
      linarith [h 0, hx 0]
    · intro x _; simp [law]
  actuator_holo j i := Fin.cases
    ⟨fun _ => 0, differentiableOn_const _, by simp, by simp [law]⟩
    (fun a => tail_holo (U.actuator_holo j a)) i
  readout_holo := tail_holo U.readout_holo
  drift_rest := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [law]
    · exact congrFun U.drift_rest j
  readout_rest := U.readout_rest
  trajectory := path U
  initial x hx u := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [path]
    · exact congrFun (U.initial (tail x) (tail_cube hx) u) j
  solves := path_solves U
  invariant u x T hx₀ hx := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [head_eq (b := (T:ℝ)) (n := n) hx ⟨T.2, le_rfl⟩, abs_mul, abs_of_pos (exp_pos _)]
      exact (mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr (neg_nonpos.mpr T.2))
        (abs_nonneg _)).trans (by simpa using hx₀ 0)
    · exact U.invariant u (fun s => tail (x s)) T (tail_cube hx₀) (tail_solves hx) i
  contracts := contracts U

def ensemble {n m} (P : Ensemble n m) : Ensemble (n+1) m where
  population := P.population
  unit i := unit (P.unit i)
  weight := P.weight
  weight_pos := P.weight_pos
  weight_sum := P.weight_sum

@[simp] theorem output_ensemble {n m} (P : Ensemble n m) (u : Input m) (t : ℝ≥0) :
    output (ensemble P) u t = output P u t := rfl

/-- Repeated padding preserves every observation on the same inputs and times. -/
theorem exists_padded {n m k : ℕ} (h : n ≤ k) (P : Ensemble n m) :
    ∃ Q : Ensemble k m, ∀ u t, output Q u t = output P u t := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨P, fun _ _ => rfl⟩
  | succ k _ ih =>
    obtain ⟨Q, hQ⟩ := ih
    exact ⟨ensemble Q, hQ⟩

end PredictiveMemory.StatePadding
