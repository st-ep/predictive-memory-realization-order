import PredictiveMemory.BUpperPulseTrace
import PredictiveMemory.BUpperFutureChart
import PredictiveMemory.BUpperSamplingBudget

/-! One normalized forward pulse program, followed by an arbitrary physical
future. The duration may vary in a common complex disk, independent of the
starting states, horizon, waveform and population size. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

def pulseRange (n : ℕ) : ℝ := cellRadius n/(2*((n:ℝ)+1))
def pulseScale (n : ℕ) : ℝ := pulseRange n/480

theorem pulseRange_pos (n : ℕ) : 0 < pulseRange n := div_pos (cellRadius_pos n) (by positivity)
theorem pulseScale_pos (n : ℕ) : 0 < pulseScale n := div_pos (pulseRange_pos n) (by norm_num)

theorem pulse_range_energy {n : ℕ} {w : Upper.CState n} (h : ‖w‖ ≤ pulseRange n) :
    squaredDeviation w ≤ (cellRadius n/2)^2 := by
  let r := pulseRange n
  have hN : (1:ℝ) ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hpos := pulseRange_pos n
  have hval : r*(2*((n:ℝ)+1)) = cellRadius n := div_mul_cancel₀ _ (by positivity)
  have hN' : (n:ℝ) ≤ ((n:ℝ)+1)^2 := by nlinarith [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]
  calc
    squaredDeviation w ≤ ∑ _i : Fin n, r^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [show (w i).re^2 + (w i).im^2 = ‖w i‖^2 by rw [Complex.sq_norm,Complex.normSq_apply,←sq,←sq]]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm w i).trans h) 2
    _ = (n:ℝ)*r^2 := by simp
    _ ≤ ((n:ℝ)+1)^2*r^2 := mul_le_mul_of_nonneg_right hN' (sq_nonneg _)
    _ = (cellRadius n/2)^2 := by rw [← hval]; ring

/-- Actual endpoint of a nonnegative-duration pulse, admissible as the start
of the real future. -/
def pulseEnd {n : ℕ} (U : NormalizedUnit n 1) (u : RawInput 1) (x : Control n) (d : ℝ≥0) : Control n :=
  ⟨dilatedTrajectory U u x d 1,dilated_mem U u x d.2 zero_le_one⟩

def pulseObservation {n : ℕ} (P : Ensemble n 1) (x : Fin P.population → Control n) (u : RawInput 1)
    (v : Input 1) (t d : ℝ≥0) : ℝ :=
  ∑ i, P.weight i * (P.unit i).readout ((P.unit i).trajectory
    (pulseEnd (P.unit i) u (x i) d).val (pulseEnd (P.unit i) u (x i) d).2 v t)

theorem pulse_observation_chart {n : ℕ} (P : Ensemble n 1) (x : Fin P.population → Control n)
    (u : RawInput 1) (v : Input 1) (t : ℝ≥0) :
    ∃ f : ℂ → ℂ, DiffContOnCl ℂ f (ball 0 1) ∧ (∀ p ∈ sphere (0:ℂ) 1, ‖f p‖ ≤ 20) ∧
      ∀ s : ℝ≥0, s ≤ 1 → f s = (pulseObservation P x u v t (⟨pulseScale n,(pulseScale_pos n).le⟩*s) : ℂ) := by
  let W := ball (0:ℂ) 2
  let r := pulseRange n
  let c := pulseScale n
  have hr : 0 < r := pulseRange_pos n
  have hc : 0 < c := pulseScale_pos n
  have hrsmall : r ≤ 1/16 := by
    apply le_trans _ (min_le_right (chordRadius n/4) (1/16))
    change cellRadius n/(2*((n:ℝ)+1)) ≤ cellRadius n
    apply div_le_self (cellRadius_pos n).le
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hw (p : ℂ) (hp : p ∈ W) : ‖p‖ ≤ 2 := (mem_ball_zero_iff.mp hp).le
  let θ := fun p : ℂ => (c:ℂ)*p
  have hθ : DifferentiableOn ℂ θ W := differentiableOn_id.const_mul _
  have hlen (p : ℂ) (hp : p ∈ W) : ‖θ p‖ ≤ 2*c := by
    rw [show θ p = (c:ℂ)*p from rfl,norm_mul,Complex.norm_of_nonneg hc.le,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (hw p hp) hc.le
  let d (s : ℝ≥0) : ℝ≥0 := ⟨c,hc.le⟩*s
  have hsW (s : ℝ≥0) (hs : s ≤ 1) : (s:ℂ) ∈ W := by
    apply mem_ball_zero_iff.mpr
    change ‖((s:ℝ):ℂ)‖ < 2
    exact (Complex.norm_real (s:ℝ)).trans_le (by simp [Real.norm_eq_abs] : ‖(s:ℝ)‖ ≤ (s:ℝ)) |>.trans_lt ((show (s:ℝ) ≤ 1 from hs).trans_lt (by norm_num))
  have unitChart (i : Fin P.population) :
      ∃ f : ℂ → ℂ, DifferentiableOn ℂ f W ∧ (∀ p ∈ W, ‖f p‖ ≤ 20) ∧
        ∀ s : ℝ≥0, s ≤ 1 → f s = ((P.unit i).readout ((P.unit i).trajectory
          (pulseEnd (P.unit i) u (x i) (d s)).val (pulseEnd (P.unit i) u (x i) (d s)).2 v t) : ℂ) := by
    let U := P.unit i
    let z := x i
    let Z := Upper.complexify z.val
    obtain ⟨Y,hY,hsol,htrace⟩ := pulse_chart_trace U u (W:=W) isOpen_ball z hr hrsmall
      (show 0 ≤ 2*c by positivity) (show 2*c*120 ≤ r/2 by dsimp [c,pulseScale,r]; linarith) θ hθ hlen
      (fun _ => Z) (differentiableOn_const _) (fun _ _ => by simpa [Z] using (half_pos hr).le)
    obtain ⟨F,hF,hcube,hFreal⟩ := future_unit_chart U (inputRep v) z (W:=W) isOpen_ball (fun p => Y p 1) (hY 1)
      (fun p hp => pulse_range_energy (by simpa only [←dist_eq_norm] using (hsol p hp 1).1)) t.2
    obtain ⟨D,hD,hB,hreal⟩ := U.readout_holo
    refine ⟨D ∘ F,hD.comp hF hcube,fun p hp => hB _ (hcube _ hp),fun s hs => ?_⟩
    have htr := htrace (s:ℂ) (hsW s hs) z (d s) (d s).2 (by simp [θ,d]) rfl 1
    have hfuture := hFreal (s:ℂ) (hsW s hs) (pulseEnd U u z (d s)) (by simpa only [pulseEnd,Set.Icc.coe_top] using htr)
    have hv : inputOf (inputRep v) = v := Quotient.out_eq v
    rw [hv] at hfuture
    change D (F (s:ℂ)) = _
    rw [hfuture]
    apply hreal
    exact U.invariant _ _ t (by rw [U.initial]; exact (pulseEnd U u z (d s)).2) (U.solves _ _ _ _)
  choose f hF hB hreal using unitChart
  let F := fun p : ℂ => ∑ i, (P.weight i:ℂ)*f i p
  have holo : DifferentiableOn ℂ F W := fun p hp => DifferentiableWithinAt.fun_sum fun i _ => (hF i p hp).const_mul _
  have onUnit : closedBall (0:ℂ) 1 ⊆ W := closedBall_subset_ball (by norm_num)
  refine ⟨F,⟨holo.mono (ball_subset_closedBall.trans onUnit),holo.continuousOn.mono (closure_ball_subset_closedBall.trans onUnit)⟩,?_,?_⟩
  · intro p hp
    apply (norm_sum_le ..).trans
    calc ∑ i, ‖(P.weight i:ℂ)*f i p‖ ≤ ∑ i, P.weight i*20 := by
           apply Finset.sum_le_sum
           intro i _
           rw [norm_mul,Complex.norm_of_nonneg (P.weight_pos i).le]
           exact mul_le_mul_of_nonneg_left (hB i p (onUnit (sphere_subset_closedBall hp))) (P.weight_pos i).le
         _ = 20 := by rw [← Finset.sum_mul,P.weight_sum,one_mul]
  · intro s hs
    simp only [F,hreal _ s hs,pulseObservation,d,c,Complex.ofReal_sum,Complex.ofReal_mul]


/-- The universal signed row applied to actual measured outputs after one
dilated program and a common arbitrary continuation. Both the times and the
coefficients are fixed before the plant or its initial states are chosen. -/
theorem physical_pulse_sampler (n k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∃ (N : ℕ) (duration : ℕ → ℝ≥0) (w : ℕ → ℝ),
      (∀ i, (duration i:ℝ) ≤ pulseScale n/2) ∧
      (∑ i ∈ Finset.range N, |w i|) ≤ C*L^(2*k) ∧
      ∀ (P : Ensemble n 1) (x : Fin P.population → Control n) (u : RawInput 1) (v : Input 1) (t : ℝ≥0),
        ∃ f : ℂ → ℂ, DiffContOnCl ℂ f (ball 0 1) ∧
          (∀ s : ℝ≥0, s ≤ 1 → f s = (pulseObservation P x u v t (⟨pulseScale n,(pulseScale_pos n).le⟩*s):ℂ)) ∧
          ‖iteratedDeriv k f 0 - ∑ i ∈ Finset.range N, (w i:ℂ)*(pulseObservation P x u v t (duration i):ℂ)‖ ≤ Real.exp (-L)/64 := by
  obtain ⟨C,hC,hbudget⟩ := forward_sampling_budget k
  refine ⟨C,hC,?_⟩
  filter_upwards [hbudget] with L hL
  obtain ⟨N,s,w,hs,hw,hF⟩ := hL
  let probe (i : ℕ) : ℝ≥0 := ⟨s i,(hs i).1⟩
  let A : ℝ≥0 := ⟨pulseScale n,(pulseScale_pos n).le⟩
  refine ⟨N,(A*probe ·),w,fun i => ?_,hw,fun P x u v t => ?_⟩
  · change pulseScale n*s i ≤ _
    linarith only [mul_le_mul_of_nonneg_left (hs i).2 (pulseScale_pos n).le]
  · obtain ⟨f,hf,hb,hreal⟩ := pulse_observation_chart P x u v t
    refine ⟨f,hf,hreal,?_⟩
    have h := hF f hf hb
    have trace (i : ℕ) : f (s i) = (pulseObservation P x u v t (A*probe i):ℂ) :=
      hreal (probe i) (show s i ≤ 1 from (hs i).2.trans (by norm_num))
    simpa only [trace] using h

end PredictiveMemory.Cubic
