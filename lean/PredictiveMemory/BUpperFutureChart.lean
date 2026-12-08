import PredictiveMemory.BUpperChordIteration
import PredictiveMemory.BUpperFixedWindow

/-! Uniform holomorphic propagation of a complex initial family through an
arbitrarily long, fixed, measurable physical future. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

private def futureX {n : ℕ} (U : NormalizedUnit n 1) (u : RawInput 1) (x : Control n) : ℝ → State n :=
  U.trajectory x.val x.property (inputOf u)

private theorem futureX_mem {n : ℕ} (U : NormalizedUnit n 1) (u : RawInput 1) (x : Control n) {t : ℝ}
    (ht : 0 ≤ t) : futureX U u x t ∈ cube n :=
  U.invariant _ _ ⟨t,ht⟩ (by change U.trajectory x.val _ _ 0 ∈ cube n; rw [U.initial]; exact x.2) (U.solves _ _ _ _)

private theorem futureX_speed {n : ℕ} (U : NormalizedUnit n 1) (u : RawInput 1) (x : Control n) {s τ : ℝ}
    (hτ : 0 ≤ τ) (hs : 0 ≤ s) :
    dist (Upper.complexify (futureX U u x (s+τ))) (Upper.complexify (futureX U u x τ)) ≤ 40*s := by
  let T : ℝ≥0 := ⟨s+τ,add_nonneg hs hτ⟩
  have h := (Upper.path_lipschitz U (T:=T) (U.solves x.val x.property (inputOf u) T)
    (fun _ ht => futureX_mem U u x ht.1)).dist_le_mul
    (x:=s+τ) ⟨T.2,le_rfl⟩ (y:=τ) ⟨hτ,le_add_of_nonneg_left hs⟩
  rw [Upper.complexify_dist]
  norm_num [Real.dist_eq,abs_of_nonneg hs] at h
  exact h

private structure FutureEndpoint {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} (U : NormalizedUnit n 1) (u : RawInput 1) (x : Control n)
    (W : Set V) (init : V → Upper.CState n) (τ : ℝ) where
  value : V → Upper.CState n
  holo : DifferentiableOn ℂ value W
  energy : ∀ p ∈ W, squaredDeviation (value p - Upper.complexify (futureX U u x τ)) ≤ (cellRadius n/2)^2
  trace_eq : ∀ p ∈ W, ∀ y : Control n, init p = Upper.complexify y.val → value p = Upper.complexify (futureX U u y τ)

private theorem future_step {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {n : ℕ} (U : NormalizedUnit n 1) (u : RawInput 1) (x : Control n)
    {W : Set V} (hW : IsOpen W) {init : V → Upper.CState n} {τ ℓ : ℝ}
    (hτ : 0 ≤ τ) (hℓ : 0 < ℓ) (hsize : ℓ*120 ≤ cellRadius n/2)
    (E : FutureEndpoint U u x W init τ) : Nonempty (FutureEndpoint U u x W init (ℓ+τ)) := by
  let r := cellRadius n
  let center : Control n := ⟨futureX U u x τ,futureX_mem U u x hτ⟩
  let c := Upper.complexify center.val
  have hpos : 0 < r := cellRadius_pos n
  have hr : r ≤ 1/16 := min_le_right _ _
  have hrR : r ≤ chordRadius n/4 := min_le_left _ _
  have hc (p : V) (hp : p ∈ W) : dist (E.value p) c ≤ r/2 := by
    rw [dist_eq_norm]
    exact norm_of_deviation (half_pos hpos).le (E.energy p hp)
  obtain ⟨Y,hY,H⟩ := normalized_fixed_window U u hW center hpos hr hℓ hsize τ E.value E.holo hc
  have compare (p : V) (hp : p ∈ W) (y : Control n) {M : ℝ} (hM : 0 ≤ M)
      (hy : dist (Upper.complexify (futureX U u y τ)) c ≤ r/2)
      (he : squaredDeviation (E.value p - Upper.complexify (futureX U u y τ)) ≤ M) :
      squaredDeviation (Y p ℓ - Upper.complexify (futureX U u y (ℓ+τ))) ≤ M := by
    obtain ⟨_,hb,hI,heq⟩ := H p hp
    have hy₀ : Y p 0 = E.value p := by simpa using heq 0 ⟨le_rfl,hℓ.le⟩
    have hf := reference_window_comparison U u u 0 0 (by simp) hℓ.le (futureX U u y) (Y p)
      (fun _ hs => futureX_mem U u y (add_nonneg hs.1 hτ))
      (by simpa only [chordRaw_same] using real_unit_increment U u y hτ hℓ.le)
      (M:=M) (by simpa [chordAllowance] using hM)
    apply hf
    · intro s _; exact Upper.ball_subset_tube center.2 ((hb s).trans_lt (by linarith : r < 1/4))
    · intro s hs
      have hv := futureX_speed U u y hτ hs.1
      have h₁ := dist_triangle_right (Y p s) (Upper.complexify (futureX U u y (s+τ))) c
      have h₂ := dist_triangle (Upper.complexify (futureX U u y (s+τ))) (Upper.complexify (futureX U u y τ)) c
      change ℓ*120 ≤ r/2 at hsize
      linarith only [h₁,h₂,hv,hy,hb s,hs.2,hsize,hrR,hpos]
    · exact hI
    · intro s hs
      rw [hy₀]
      exact heq s hs
    · simpa only [hy₀] using he
  refine ⟨⟨fun p => Y p ℓ,hY ℓ,fun p hp => compare p hp x (sq_nonneg _) (by simpa [c,center] using (half_pos hpos).le) (E.energy p hp),?_⟩⟩
  intro p hp y hinit
  have he := E.trace_eq p hp y hinit
  have h := compare p hp y le_rfl (he ▸ hc p hp) (by simp [he,squaredDeviation])
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (norm_of_deviation (s:=0) le_rfl (by simpa using h)))

/-- A single complex neighborhood of the real initial state suffices for
every measurable future duration. The chart agrees with the plant whenever
its prescribed initial point is real. -/
theorem future_unit_chart {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {n : ℕ} (U : NormalizedUnit n 1) (u : RawInput 1) (x : Control n)
    {W : Set V} (hW : IsOpen W) (init : V → Upper.CState n)
    (hi : DifferentiableOn ℂ init W)
    (he : ∀ p ∈ W, squaredDeviation (init p - Upper.complexify x.val) ≤ (cellRadius n/2)^2)
    {s : ℝ} (hs : 0 ≤ s) :
    ∃ Y : V → Upper.CState n, DifferentiableOn ℂ Y W ∧ (∀ p ∈ W, Y p ∈ tube n) ∧
      ∀ p ∈ W, ∀ y : Control n, init p = Upper.complexify y.val →
        Y p = Upper.complexify (U.trajectory y.val y.2 (inputOf u) s) := by
  let r := cellRadius n
  have hr : 0 < r := cellRadius_pos n
  have first : FutureEndpoint U u x W init 0 :=
    ⟨init,hi,by simpa only [futureX,U.initial] using he,fun p _ y h => by simpa [futureX,U.initial] using h⟩
  have hEnd : Nonempty (FutureEndpoint U u x W init s) := by
    rcases hs.eq_or_lt with hzero | hpos
    · subst s; exact ⟨first⟩
    · obtain ⟨N,hN⟩ := exists_nat_gt (s*240/r)
      have hN₀ : (0:ℝ) < N := (by positivity : 0 ≤ s*240/r).trans_lt hN
      let ℓ := s/(N:ℝ)
      have hℓ : 0 < ℓ := div_pos hpos hN₀
      have e : ℓ*(N:ℝ) = s := div_mul_cancel₀ _ hN₀.ne'
      have hsize : ℓ*120 ≤ cellRadius n/2 := by
        apply le_of_mul_le_mul_right (a:=(N:ℝ)) _ hN₀
        have hh := (div_lt_iff₀ hr).mp hN
        change ℓ*120*N ≤ r/2*N
        nlinarith only [hh,e]
      have iter (k : ℕ) : Nonempty (FutureEndpoint U u x W init ((k:ℝ)*ℓ)) := by
        induction k with
        | zero => simpa using (show Nonempty (FutureEndpoint U u x W init 0) from ⟨first⟩)
        | succ k IH =>
          obtain ⟨E⟩ := IH
          convert future_step U u x hW (mul_nonneg (Nat.cast_nonneg k) hℓ.le) hℓ hsize E using 1
          push_cast
          ring_nf
      simpa only [mul_comm (N:ℝ) ℓ,e] using iter N
  obtain ⟨E⟩ := hEnd
  refine ⟨E.value,E.holo,fun p hp => ?_,E.trace_eq⟩
  apply Upper.ball_subset_tube (futureX_mem U u x hs)
  rw [mem_ball,dist_eq_norm]
  have h := norm_of_deviation (half_pos hr).le (E.energy p hp)
  have hsmall : r ≤ 1/16 := min_le_right _ _
  linarith only [h,hsmall]

end PredictiveMemory.Cubic
