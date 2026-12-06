import PredictiveMemory.LowerPulseFlow
import PredictiveMemory.ObservableSphere

/-! Observation along a segment of reachable joint plant states, including the
equal-weight normalization and the shared measurable continuation. -/

noncomputable section
open Set MeasureTheory
open scoped NNReal
namespace PredictiveMemory.LowerPulse

def segmentState {n : ℕ} (x y : State n) (θ : ℝ) : State n :=
  fun j => (1-θ) * x j + θ * y j

theorem segment_mem_cube {n : ℕ} {x y : State n} (hx : x ∈ cube n) (hy : y ∈ cube n)
    {θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) : segmentState x y θ ∈ cube n := by
  intro j
  calc
    _ ≤ |(1-θ) * x j| + |θ * y j| := abs_add_le _ _
    _ = (1-θ) * |x j| + θ * |y j| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hθ.2),abs_of_nonneg hθ.1]
    _ ≤ (1-θ) * 1 + θ * 1 := add_le_add
      (mul_le_mul_of_nonneg_left (hx j) (sub_nonneg.mpr hθ.2))
      (mul_le_mul_of_nonneg_left (hy j) hθ.1)
    _ = 1 := by ring

def observe {n m : ℕ} (U : NormalizedUnit n m) (v : Input m) (t : ℝ≥0) (x : Control n) : ℝ :=
  U.readout (U.trajectory x.val x.property v t)

/-- The unit's scalar output under one fixed shared future, as its initial state
runs from the endpoint of history `aNeg` to the endpoint of history `aPos`. -/
def segmentRead {n m : ℕ} (U : NormalizedUnit n m) {T : ℝ≥0} (aNeg aPos : Past m T)
    (v : Input m) (t : ℝ≥0) (θ : ℝ) : ℝ :=
  if hθ : θ ∈ Icc (0:ℝ) 1 then
    observe U v t ⟨segmentState (reached U aNeg) (reached U aPos) θ,
      segment_mem_cube (reached_mem _ _) (reached_mem _ _) hθ⟩
  else 0

/-- The averaged directional probe witnessed on a reachable segment gives exactly the
corresponding scalar physical difference, with one common input and read time. -/
theorem normalized_probe_identity {n m : ℕ} (P : Ensemble n m)
    (hw : ∀ i, P.weight i = 1/(P.population:ℝ)) {T : ℝ≥0}
    (aNeg aPos : Past m T) (v : Input m) (t : ℝ≥0) (R : ℝ)
    (α : Fin P.population → ℝ) (probe : Fin P.population → ℝ → ℝ)
    (hc : ∀ i, ContinuousOn (segmentRead (P.unit i) aNeg aPos v t) (Icc 0 1))
    (hd : ∀ i θ, θ ∈ Ioo (0:ℝ) 1 →
      HasDerivAt (segmentRead (P.unit i) aNeg aPos v t) (2*R*α i*probe i θ) θ)
    (hint : ∀ i, IntervalIntegrable (probe i) volume 0 1) :
    cutOutput P T aPos v t - cutOutput P T aNeg v t =
      (2*R/(P.population:ℝ)) * ∑ i, α i * ∫ θ in (0:ℝ)..1, probe i θ := by
  have h (i : Fin P.population) := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (zero_le_one : (0:ℝ) ≤ 1) (hc i) (hd i) ((hint i).const_mul (2*R*α i))
  have hdiff (i : Fin P.population) :
      (P.unit i).readout ((P.unit i).trajectory (reached (P.unit i) aPos) (reached_mem _ _) v t) -
      (P.unit i).readout ((P.unit i).trajectory (reached (P.unit i) aNeg) (reached_mem _ _) v t) =
        (2*R*α i) * ∫ θ in (0:ℝ)..1, probe i θ := by
    have hi := (h i).symm
    let x := reached (P.unit i) aNeg
    let y := reached (P.unit i) aPos
    have h₀ (h : segmentState x y 0 ∈ cube n) : (⟨_,h⟩ : Control n) = ⟨x,reached_mem _ _⟩ :=
      Subtype.ext (funext fun j => by simp [segmentState])
    have h₁ (h : segmentState x y 1 ∈ cube n) : (⟨_,h⟩ : Control n) = ⟨y,reached_mem _ _⟩ :=
      Subtype.ext (funext fun j => by simp [segmentState])
    simp only [segmentRead,show (1:ℝ) ∈ Icc 0 1 by simp,show (0:ℝ) ∈ Icc 0 1 by simp,
      dite_true,intervalIntegral.integral_const_mul] at hi
    rw [h₁,h₀] at hi
    exact hi
  rw [cutOutput_eq_weighted_future,cutOutput_eq_weighted_future,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_sub,hdiff,hw]
  ring

/-- Turning pulse and differential estimates into the physical sphere consumed by
the static-order collision: the future and time may depend on the antipodal pair. -/
def observableSphere_of_probes {n m N : ℕ} (P : Ensemble n m)
    (hw : ∀ i, P.weight i = 1/(P.population:ℝ)) (T : ℝ≥0)
    (a : Replay.WriteSphere N → Past m T) (R κ : ℝ) (hR : 0 ≤ R)
    (α : Replay.WriteSphere N → Fin P.population → ℝ)
    (hcont : ∀ p η, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ q,
      dist q p < δ → pastDist (a p) (a q) < η)
    (hprobe : ∀ p, ∃ (v : Input m) (t : ℝ≥0) (probe : Fin P.population → ℝ → ℝ),
      (∀ i, ContinuousOn (segmentRead (P.unit i) (a (-p)) (a p) v t) (Icc 0 1)) ∧
      (∀ i θ, θ ∈ Ioo (0:ℝ) 1 →
       HasDerivAt (segmentRead (P.unit i) (a (-p)) (a p) v t) (2*R*α p i*probe i θ) θ) ∧
      (∀ i, IntervalIntegrable (probe i) volume 0 1) ∧
      κ ≤ |∑ i, α p i * ∫ θ in (0:ℝ)..1, probe i θ|) :
    ObservableSphere P N (R*κ/(P.population:ℝ)) := by
  refine ⟨T,a,hcont,fun p => ?_⟩
  obtain ⟨v,t,b,hc,hd,hi,hκ⟩ := hprobe p
  refine ⟨v,t,?_⟩
  rw [normalized_probe_identity P hw (a (-p)) (a p) v t R (α p) b hc hd hi,
    abs_mul, abs_of_nonneg (show 0 ≤ 2*R/(P.population:ℝ) by positivity)]
  calc
    _ = (2*R/(P.population:ℝ)) * κ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hκ (by positivity)

end PredictiveMemory.LowerPulse
