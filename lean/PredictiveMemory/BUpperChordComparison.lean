import PredictiveMemory.BUpperChordEnergy
import PredictiveMemory.BUpperChordReference

/-! Comparing a chord cell path to a genuine real trajectory for the same population unit. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

def chordRadius (n : ℕ) : ℝ := (chord_driver_deviation n).choose

theorem chordRadius_pos (n : ℕ) : 0 < chordRadius n := (chord_driver_deviation n).choose_spec.1

def chordAllowance (n : ℕ) (p : ℂ) (q : unitInterval) : ℝ := (240*(n:ℝ)*‖p-(q.val:ℂ)‖)^2

theorem norm_of_deviation {n : ℕ} {w : Upper.CState n} {s : ℝ} (hs : 0 ≤ s) (h : squaredDeviation w ≤ s^2) :
    ‖w‖ ≤ s := by
  apply (pi_norm_le_iff_of_nonneg hs).mpr
  intro i
  have he : ((w i).re^2+(w i).im^2) ≤ squaredDeviation w :=
    Finset.single_le_sum (f:=fun j => (w j).re^2+(w j).im^2) (fun j _ => by positivity) (Finset.mem_univ i)
  have hi : ‖w i‖^2 ≤ s^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,←sq,←sq]
    exact he.trans h
  exact (sq_le_sq₀ (norm_nonneg _) hs).mp hi

/-- Perturbed analytic path compared with any genuine reference primitive.
The prescribed energy budget is preserved on every window, including
an analytic perturbation of the initial condition. -/
theorem reference_window_comparison {n : ℕ} (U : NormalizedUnit n 1) (a b : RawInput 1) (p : ℂ)
    (q : unitInterval) (hp : ‖p‖ ≤ 2) {τ ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (X : ℝ → State n) (Y : ℝ → Upper.CState n)
    (hmem : ∀ s ∈ Icc (0:ℝ) ℓ, X (s+τ) ∈ cube n)
    (hreal : let G := fun t => Upper.complexify (U.field (X (t+τ)) ((chordRaw a b q).val (t+τ)))
      IntervalIntegrable G volume 0 ℓ ∧ ∀ t ∈ Icc (0:ℝ) ℓ,
      Upper.complexify (X (t+τ)) = Upper.complexify (X (0+τ)) + ∫ s in (0:ℝ)..t, G s)
    {M : ℝ} (hM : chordAllowance n p q ≤ M)
    (hTube : ∀ s ∈ Icc (0:ℝ) ℓ, Y s ∈ tube n)
    (hNear : ∀ s ∈ Icc (0:ℝ) ℓ, dist (Y s) (Upper.complexify (X (s+τ))) < chordRadius n)
    (hI : IntervalIntegrable (fun s => chordDriver U a b p (s+τ) (Y s)) volume 0 ℓ)
    (he : ∀ s ∈ Icc (0:ℝ) ℓ, Y s = Y 0 + ∫ t in (0:ℝ)..s, chordDriver U a b p (t+τ) (Y t))
    (hstart : squaredDeviation (Y 0 - Upper.complexify (X τ)) ≤ M) :
    squaredDeviation (Y ℓ - Upper.complexify (X (ℓ+τ))) ≤ M := by
  let v := chordRaw a b q
  let w (s : ℝ) := Y s - Upper.complexify (X (s+τ))
  let F (s : ℝ) := chordDriver U a b p (s+τ) (Y s)
  let G (s : ℝ) := Upper.complexify (U.field (X (s+τ)) (v.val (s+τ)))
  have hG : IntervalIntegrable G volume 0 ℓ := hreal.1
  apply primitive_deviation_barrier (w:=w) (f:=F-G) (R:=chordRadius n) (C:=160) hℓ (hI.sub hG)
  · intro s hs
    have hF : ‖F s‖ ≤ 120 := by
      apply (norm_add_le _ _).trans
      rw [norm_smul]
      linarith only [chordRow_bound U 0 (hTube s hs),mul_le_mul (chordSignal_bound a b hp (s+τ))
        (chordRow_bound U 1 (hTube s hs)) (norm_nonneg _) (by norm_num : (0:ℝ)≤5)]
    have hG' : ‖G s‖ ≤ 40 := by
      change ‖Upper.complexify _‖ ≤ 40
      rw [norm_complexify]
      exact (Upper.field_norm U (hmem s hs) _).trans_eq (by norm_num)
    exact (norm_sub_le (F s) (G s)).trans (by norm_num; linarith)
  · intro s hs; simpa only [w,← dist_eq_norm] using (hNear s hs).le
  · intro s hs
    have hI' (b : ℝ) (hb : b ∈ Icc (0:ℝ) ℓ) : uIcc (0:ℝ) b ⊆ uIcc (0:ℝ) ℓ := by
      rw [uIcc_of_le hb.1,uIcc_of_le hℓ]; exact Icc_subset_Icc_right hb.2
    have er : Upper.complexify (X (s+τ)) = Upper.complexify (X (0+τ)) + ∫ t in (0:ℝ)..s, G t := hreal.2 s hs
    change _ = _ + ∫ t in (0:ℝ)..s, F t-G t
    rw [intervalIntegral.integral_sub (hI.mono_set (hI' s hs)) (hG.mono_set (hI' s hs))]
    change Y s - Upper.complexify (X (s+τ)) = (Y 0 - Upper.complexify (X (0+τ))) + _
    rw [he s hs,er]
    change (Y 0 + ∫ t in (0:ℝ)..s, F t) - (Upper.complexify (X (0+τ)) + ∫ t in (0:ℝ)..s, G t) = _
    abel
  · simpa only [w,zero_add] using hstart
  · intro s hs
    have hc := (chord_driver_deviation n).choose_spec.2 U a b q p (s+τ)
      ⟨X (s+τ),hmem s (Ioc_subset_Icc_self hs)⟩ (Y s) (hNear s (Ioc_subset_Icc_self hs))
    change 2*realPair (w s) (F s-G s) ≤ -squaredDeviation (w s)/3+3*(80*(n:ℝ)*‖p-(q.val:ℂ)‖)^2 at hc
    change 2*realPair (w s) (F s-G s) ≤ (M-squaredDeviation (w s))/3
    dsimp only [chordAllowance] at hM
    linarith only [hc,hM]

/-- The size of a perturbation does not accumulate with the number of completed
cells. For real `p=q` the allowance vanishes, giving equality with the selected
physical trajectory, provided it agreed at cell entry. -/
theorem chord_window_comparison {n : ℕ} (U : NormalizedUnit n 1) (a b : RawInput 1) (p : ℂ)
    (q : unitInterval) (hp : ‖p‖ ≤ 2) {τ ℓ : ℝ} (hτ : 0 ≤ τ) (hℓ : 0 ≤ ℓ)
    (Y : ℝ → Upper.CState n)
    (hTube : ∀ s ∈ Icc (0:ℝ) ℓ, Y s ∈ tube n)
    (hNear : ∀ s ∈ Icc (0:ℝ) ℓ, dist (Y s) (Upper.complexify (realChordState U a b q (s+τ))) < chordRadius n)
    (hI : IntervalIntegrable (fun s => chordDriver U a b p (s+τ) (Y s)) volume 0 ℓ)
    (he : ∀ s ∈ Icc (0:ℝ) ℓ, Y s = Y 0 + ∫ t in (0:ℝ)..s, chordDriver U a b p (t+τ) (Y t))
    (hstart : squaredDeviation (Y 0 - Upper.complexify (realChordState U a b q τ)) ≤ chordAllowance n p q) :
    squaredDeviation (Y ℓ - Upper.complexify (realChordState U a b q (ℓ+τ))) ≤ chordAllowance n p q :=
  reference_window_comparison U a b p q hp hℓ (realChordState U a b q) Y
    (fun _ hs => realChordState_mem U a b q (add_nonneg hs.1 hτ)) (real_chord_increment U a b q hτ hℓ)
    le_rfl hTube hNear hI he hstart

end PredictiveMemory.Cubic
