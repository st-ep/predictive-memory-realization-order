import PredictiveMemory.BExperimentBankDiagonal
import PredictiveMemory.CubicBankKernels

/-! Uniform kernel-weight constants for the lower bank's specific positive
core. All estimates are for the single unified concrete score design. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped BigOperators NNReal Topology
namespace PredictiveMemory.CubicExperiment.Packing
open Calendar Replay ScoreDesign

def unitArm (k : ℕ) := exp (-7)*((1/2:ℝ)^(k+2)*(1/100))^(2*k+1)
def unitWeight (k : ℕ) := ((unitArm k)*(1/32)*(unitArm k)*(1/4)) /
  ((32*(4/100:ℝ))^(2*k+1)*(32*(5/100:ℝ))^(2*k+1))

theorem unitWeight_pos (k : ℕ) : 0 < unitWeight k := by unfold unitWeight unitArm; positivity

theorem core_kernels_eventually {a c : ℝ} (s : Scales a) (hc : 0 < c)
    (hrad : ∀ m, ∑ j ∈ Finset.range m, SpatialBell.radius c s.β₀ j ≤ 1/4)
    (accuracy : ℝ) {R : ℕ} (hR : 0 < R) :
    ∀ᶠ N : ℕ in atTop, ∀ (hN : 1 < (N:ℝ)) (hS : 0 < count (2/100) (margin N) (width s N) s.k),
      let D := designAt s (-1/100) (2/100) c accuracy R N hN hS
      (∀ y, |y| ≤ 1 → 1/2 ≤ D.bell y) ∧ 1/100 ≤ 2*((4/100:ℝ)-D.velocityWidth) ∧
      (∀ y ∈ Icc (0:ℝ) (11*margin N*D.width 0/(4/100)), exp (-7) ≤ |D.span y|) ∧
      (∀ y ∈ Icc (delayCenter N-4) (delayCenter N+4), 1/32 ≤ D.delay y) ∧
      ∀ y ∈ Icc (0:ℝ) (4*R*delayCenter N), 1/4 ≤ D.smoothing y := by
  have hd := (tendsto_natCast_atTop_atTop.const_mul_atTop delayUnit_pos).eventually_ge_atTop 4
  have hg' : s.γ < 1 := s.span.2.2.1.trans s.span.2.2.2.2.2
  have hvel : Tendsto (fun N => margin N*width s N 0) atTop (𝓝 0) := by simpa using margin_width_tendsto s 1 0 (Nat.zero_le _)
  filter_upwards [eventually_ge_atTop 2,hd,span_core_eventually s.span.1 hg' (by norm_num : (0:ℝ)<275),
    smoothing_core_eventually accuracy hR,hvel.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/100))] with N hn hH hs hκ hv hN hS
  let D := designAt s (-1/100) (2/100) c accuracy R N hN hS
  refine ⟨fun y hy => SpatialBell.near_zero hc _ (hrad _) hy,?_,?_,?_,hκ⟩
  · change 1/100 ≤ 2*((4/100:ℝ)-margin N*width s N 0); linarith
  · intro y hy
    have h := hy.2
    change y ≤ 11*margin N*width s N 0/(4/100) at h
    have hp : (0:ℝ)<N := by linarith
    rw [width,s.first_width,rpow_neg hp.le,rpow_one] at h
    exact (hs _ hy.1 (h.trans_eq (by ring))).trans (le_abs_self _)
  · intro y hy
    have hH' : 4 ≤ delayCenter N := (delayCenter_eq N).symm ▸ hH
    exact delay_near hn (by linarith [hy.1]) (abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩)

/-- This is the true, strictly positive normalized weight on every signed
matched pair at a fixed sufficiently large N. The factor does not depend
on the period P, number of repetitions R, or selected bin entry. -/
theorem bank_positive_eventually {a c : ℝ} (s : Scales a) (hc : 0 < c)
    (hrad : ∀ m, ∑ j ∈ Finset.range m, SpatialBell.radius c s.β₀ j ≤ 1/4) (accuracy : ℝ) {R : ℕ} (hR : 0 < R) :
    ∀ᶠ N : ℕ in atTop, ∀ (hN : 1 < (N:ℝ)) (hS : 0 < count (2/100) (margin N) (width s N) s.k),
      let D := designAt s (-1/100) (2/100) c accuracy R N hN hS
      ∀ (J : ℕ) (P H t : ℝ≥0) (ss vv : List Segment) (p q : WriteSphere (J*(count (2/100) (margin N) (width s N) s.k)/4))
        (i : Fin J) (l : Fin (count (2/100) (margin N) (width s N) s.k)),
        (H:ℝ)=delayCenter N → 4 < (P:ℝ) → J*(P:ℝ) ≤ H → resting ss →
        (duration ss:ℝ)+H+i.val*P+4 ≤ t → (t:ℝ) ≤ 4*R*H →
        unitWeight s.k*D.widthMass^2 ≤ D.coreWeight l (writeStart ss i P) (readStart ss i P H)
          (bankInput (designBank D J P H (margin N)) ss vv p q) t := by
  filter_upwards [designAt_lanes s c accuracy R,core_kernels_eventually s hc hrad accuracy hR] with N hl hk hN hS
  dsimp only
  intro J P H t ss vv p q i l he hP hH hrest hlo hhi
  obtain ⟨sw,sr,geom⟩ := hl hN hS
  obtain ⟨hB,hw,hs,hD,hκ⟩ := hk hN hS
  let D := designAt s (-1/100) (2/100) c accuracy R N hN hS
  have h := bank_diagonal_weight sw sr hP hH ss vv hrest p q t i l (geom l) (b:=1/2) (c:=1/100)
    (by constructor <;> norm_num) (by constructor <;> norm_num) hB hw (exp_pos (-7)).le
    (by norm_num : (0:ℝ) ≤ 1/32) (by norm_num : (0:ℝ) ≤ 1/4) hs (he.symm ▸ hD) (fun y hy => by
      apply hκ
      rw [← he]
      exact ⟨(sub_nonneg.mpr hlo).trans hy.1,(hy.2.trans (sub_le_self _ (add_nonneg (add_nonneg (duration ss).2 H.2) (mul_nonneg (Nat.cast_nonneg i.val) P.2)))).trans hhi⟩)
  apply le_trans _ h
  unfold unitWeight unitArm
  exact le_of_eq (by ring)

end PredictiveMemory.CubicExperiment.Packing
