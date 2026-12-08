import PredictiveMemory.BUpperChordComparison

/-! Iterating physical-time cells without any loss of the analytic parameter radius. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

def cellRadius (n : ℕ) : ℝ := min (chordRadius n/4) (1/16)

theorem cellRadius_pos (n : ℕ) : 0 < cellRadius n := lt_min (div_pos (chordRadius_pos n) (by norm_num)) (by norm_num)

def parameterRadius (n : ℕ) : ℝ := min (1/2) (cellRadius n / (480*((n:ℝ)+1)))

theorem parameterRadius_pos (n : ℕ) : 0 < parameterRadius n := lt_min (by norm_num) (div_pos (cellRadius_pos n) (by positivity))

private theorem chord_ball_norm {n : ℕ} {p : ℂ} {q : unitInterval} (hp : p ∈ ball (q.val:ℂ) (parameterRadius n)) :
    ‖p‖ ≤ 2 := by
  have hn : ‖(q.val:ℂ)‖ ≤ 1 := (Complex.norm_of_nonneg q.property.1).trans_le q.property.2
  have hdist := (mem_ball.mp hp).trans_le (min_le_left (a:=(1:ℝ)/2) _)
  have htri := dist_triangle p (q.val:ℂ) 0
  simp only [dist_zero_right] at htri
  linarith only [htri,hdist,hn]

private theorem chord_ball_width {n : ℕ} {p : ℂ} {q : unitInterval} (hp : p ∈ ball (q.val:ℂ) (parameterRadius n)) :
    240*(n:ℝ)*‖p-(q.val:ℂ)‖ ≤ cellRadius n/2 := by
  have hpos : 0 < 480*((n:ℝ)+1) := by positivity
  have hd := (lt_div_iff₀ hpos).mp ((mem_ball.mp hp).trans_le (min_le_right _ _))
  rw [dist_eq_norm] at hd
  nlinarith only [hd,norm_nonneg (p-(q.val:ℂ))]

private structure ChordEndpoint {n : ℕ} (U : NormalizedUnit n 1) (a b : RawInput 1) (q : unitInterval) (τ : ℝ) where
  value : ℂ → Upper.CState n
  holo : DifferentiableOn ℂ value (ball (q.val:ℂ) (parameterRadius n))
  energy : ∀ p ∈ ball (q.val:ℂ) (parameterRadius n),
    squaredDeviation (value p - Upper.complexify (realChordState U a b q τ)) ≤ chordAllowance n p q
  trace_eq : ∀ t : unitInterval, (t.val:ℂ) ∈ ball (q.val:ℂ) (parameterRadius n) →
    value t.val = Upper.complexify (realChordState U a b t τ)

private def initial_endpoint {n : ℕ} (U : NormalizedUnit n 1) (a b : RawInput 1) (q : unitInterval) :
    ChordEndpoint U a b q 0 where
  value := fun _ => 0
  holo := differentiableOn_const _
  energy := by intro p _; simp [realChordState_zero,Upper.complexify,squaredDeviation,chordAllowance]; positivity
  trace_eq := by intro p _; rw [realChordState_zero]; ext; simp [Upper.complexify]

private theorem endpoint_step {n : ℕ} (U : NormalizedUnit n 1) (a b : RawInput 1) (q : unitInterval)
    {τ ℓ : ℝ} (hτ : 0 ≤ τ) (hℓ : 0 < ℓ) (hsize : ℓ*120 ≤ cellRadius n/2)
    (E : ChordEndpoint U a b q τ) : Nonempty (ChordEndpoint U a b q (ℓ+τ)) := by
  let r := cellRadius n
  let W := ball (q.val:ℂ) (parameterRadius n)
  let x : Control n := ⟨realChordState U a b q τ,realChordState_mem U a b q hτ⟩
  let c := Upper.complexify x.val
  have hpos : 0 < r := cellRadius_pos n
  have hr : r ≤ 1/16 := min_le_right _ _
  have hrR : r ≤ chordRadius n/4 := min_le_left _ _
  have hc (p : ℂ) (hp : p ∈ W) : dist (E.value p) c ≤ r/2 := by
    rw [dist_eq_norm]
    exact (norm_of_deviation (by positivity) (E.energy p hp)).trans (chord_ball_width hp)
  obtain ⟨Y,hY,H⟩ := normalized_chord_window U a b (W:=W) isOpen_ball (fun _ => chord_ball_norm) x
    hpos hr hℓ hsize τ E.value E.holo hc
  have compare (p : ℂ) (hp : p ∈ W) (v : unitInterval)
      (hx : dist (Upper.complexify (realChordState U a b v τ)) c ≤ r/2)
      (he : squaredDeviation (E.value p - Upper.complexify (realChordState U a b v τ)) ≤ chordAllowance n p v) :
      squaredDeviation (Y p ℓ - Upper.complexify (realChordState U a b v (ℓ+τ))) ≤ chordAllowance n p v := by
    obtain ⟨_,hbound,hI,heq⟩ := H p hp
    have hy₀ : Y p 0 = E.value p := by simpa using heq 0 ⟨le_rfl,hℓ.le⟩
    apply chord_window_comparison U a b p v (chord_ball_norm hp) hτ hℓ.le (Y p) _ _ hI
    · intro t ht; rw [hy₀]; exact heq t ht
    · simpa only [hy₀] using he
    · intro s _; exact Upper.ball_subset_tube x.2 ((hbound s).trans_lt (by linarith : r < 1/4))
    · intro s hs
      let z := Upper.complexify (realChordState U a b v τ)
      let z' := Upper.complexify (realChordState U a b v (s+τ))
      have hv : dist z' z ≤ 40*s := real_chord_speed U a b v hτ hs.1
      have ht := dist_triangle_right (Y p s) z' c
      have ht' := dist_triangle z' z c
      change dist (Y p s) z' < chordRadius n
      change dist z c ≤ r/2 at hx
      change ℓ*120 ≤ r/2 at hsize
      linarith only [ht,ht',hv,hx,hbound s,hs.2,hsize,hrR,hpos]
  refine ⟨⟨fun p => Y p ℓ,hY ℓ,fun p hp => compare p hp q (by simpa [c,x] using (half_pos hpos).le) (E.energy p hp),?_⟩⟩
  intro v hv
  have htr := E.trace_eq v hv
  have hNear := hc v.val hv
  rw [htr] at hNear
  have h := compare v.val hv v hNear (by simp [htr,chordAllowance,squaredDeviation])
  have hnorm := norm_of_deviation (s:=(0:ℝ)) le_rfl (by simpa only [chordAllowance,sub_self,norm_zero,mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] using h)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)


/-- A chart at an arbitrary observation time for a genuine normalized unit.
The analytic radius was fixed before choosing the unit, signal or duration. -/
theorem chord_unit_chart {n : ℕ} (U : NormalizedUnit n 1) (a b : RawInput 1) (q : unitInterval) {s : ℝ} (hs : 0 ≤ s) :
    ∃ Y : ℂ → Upper.CState n, DifferentiableOn ℂ Y (ball (q.val:ℂ) (parameterRadius n)) ∧
      (∀ p ∈ ball (q.val:ℂ) (parameterRadius n), Y p ∈ tube n) ∧
      ∀ t : unitInterval, (t.val:ℂ) ∈ ball (q.val:ℂ) (parameterRadius n) → Y t.val = Upper.complexify (realChordState U a b t s) := by
  let r := cellRadius n
  have hr : 0 < r := cellRadius_pos n
  have hEnd : Nonempty (ChordEndpoint U a b q s) := by
    rcases hs.eq_or_lt with hzero | hpos
    · subst s; exact ⟨initial_endpoint U a b q⟩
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
      have iter (k : ℕ) : Nonempty (ChordEndpoint U a b q ((k:ℝ)*ℓ)) := by
        induction k with
        | zero => simpa using (show Nonempty (ChordEndpoint U a b q 0) from ⟨initial_endpoint U a b q⟩)
        | succ k IH =>
          obtain ⟨E⟩ := IH
          convert endpoint_step U a b q (mul_nonneg (Nat.cast_nonneg k) hℓ.le) hℓ hsize E using 1; push_cast; ring_nf
      simpa only [mul_comm (N:ℝ) ℓ,e] using iter N
  obtain ⟨E⟩ := hEnd
  refine ⟨E.value,E.holo,fun p hp => ?_,E.trace_eq⟩
  apply Upper.ball_subset_tube (realChordState_mem U a b q hs)
  rw [mem_ball,dist_eq_norm]
  have h := (norm_of_deviation (by positivity) (E.energy p hp)).trans (chord_ball_width hp)
  have hsmall : cellRadius n ≤ 1/16 := min_le_right _ _
  linarith only [h,hsmall]

end PredictiveMemory.Cubic
