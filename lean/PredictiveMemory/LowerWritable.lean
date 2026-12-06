import PredictiveMemory.LowerWriteSchedule
import PredictiveMemory.LowerFamilyJoint
import PredictiveMemory.LowerPulseInverse
import PredictiveMemory.LowerPulseGram

/-! A uniformly writable Euclidean ball in the actual joint plant, including
the fixed-cut pasts that attain its points and their input metric. -/
noncomputable section
open Set Metric Filter
open scoped NNReal
namespace PredictiveMemory.LowerFamily
open LowerPulse

abbrev WriteSpace (M : ℕ) := EuclideanSpace ℝ (Fin M)

structure WritableBall (n k : ℕ) (hk : 0<k) (R η : ℝ) where
  cut : ℝ≥0
  cut_le_one : cut ≤ 1
  center : Joint n k
  past : closedBall (0 : WriteSpace (N n k+n)) R → Past 1 cut
  continuous_past : ∀ p ε, 0<ε → ∃ δ : ℝ, 0<δ ∧ ∀ q,
    dist q p < δ → pastDist (past p) (past q) < ε
  reached : ∀ q ξ, LowerPulse.reached (unit hk ξ) (past q) =
    jointLocal (fun i => center i + q.val i) ξ
  near : ∀ (q : closedBall (0 : WriteSpace (N n k+n)) R) ξ,
    ‖jointLocal (fun i => center i + q.val i) ξ‖ ≤ η

/-- Transfer the quantitative endpoint inverse through a fixed-switching
schedule to the actual model input, with no output assumption on the plant. -/
def writable_of_section {n k : ℕ} (hk : 0<k) (ell : ℝ≥0) (s : WritingSchedule)
    (ht : scheduleDuration ell s ≤ 1) {ρ R η K : ℝ} (hρ : ρ≤1)
    (F : WriteSpace s.length → WriteSpace (N n k+n))
    (reach : ∀ (a : Amplitudes s.length ρ) ξ,
      LowerPulse.reached (unit hk ξ) (schedulePast hρ ell s a) = jointLocal (F a.val).ofLp ξ)
    (sectionMap : closedBall (0 : WriteSpace (N n k+n)) R → Amplitudes s.length ρ)
    (he : ∀ q, F (sectionMap q).val = F 0 + q.val)
    (hlip : ∀ q r, dist (sectionMap q) (sectionMap r) ≤ K*dist q r)
    (hK : 0 ≤ K) (hnear : ‖(F 0).ofLp‖ + R ≤ η) : WritableBall n k hk R η := by
  refine ⟨scheduleDuration ell s,ht,(F 0).ofLp,fun q => schedulePast hρ ell s (sectionMap q),?_,?_,?_⟩
  · intro p ε hε
    refine ⟨ε/(K+1),div_pos hε (by linarith),fun q hq => ?_⟩
    apply (schedulePast_dist hρ ell s _ _).trans_lt
    have hT : (scheduleDuration ell s : ℝ) ≤ 1 := by exact_mod_cast ht
    have hd := (lt_div_iff₀ (by linarith : 0<K+1)).1 hq
    rw [dist_comm q p] at hd
    calc
      _ ≤ 1*dist (sectionMap p) (sectionMap q) := mul_le_mul_of_nonneg_right hT dist_nonneg
      _ ≤ K*dist p q := (one_mul _).le.trans (hlip p q)
      _ < _ := by nlinarith [dist_nonneg (x:=p) (y:=q)]
  · intro q ξ
    rw [reach,he]
    rfl
  · intro q ξ
    have hq : ‖q.val‖ ≤ R := mem_closedBall_zero_iff.mp q.property
    have hη : 0≤η := by linarith [norm_nonneg (F 0).ofLp,norm_nonneg q.val]
    apply (pi_norm_le_iff_of_nonneg hη).mpr
    intro i
    have bounds (a : Fin (N n k+n)) : ‖(F 0) a + q.val a‖ ≤ η :=
      (norm_add_le ..).trans ((add_le_add (norm_le_pi_norm (F 0).ofLp a)
        ((PiLp.norm_apply_le q.val a).trans hq)).trans hnear)
    exact Fin.cases (bounds (firstIndex ξ)) (fun j => bounds (transverseIndex n k j)) i

end PredictiveMemory.LowerFamily
