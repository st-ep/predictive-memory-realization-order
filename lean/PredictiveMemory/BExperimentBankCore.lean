import PredictiveMemory.BExperimentBankBoxes
import PredictiveMemory.BExperimentBankCells

/-! The pointwise core conditions for the complete depth-k tree follow from
the local event calibration and exact references. Each coarser site is paid
for by the quarter-width reserved for all of its descendants. -/
noncomputable section
open Real Set MeasureTheory
open scoped NNReal BigOperators
namespace PredictiveMemory.CubicExperiment
namespace Packing

private theorem all_centers_inside {L T w lo : ℝ} (hT : 0 < T) (hw : 0 < w)
    (i : Fin (capacity L T w)) :
    marker lo T w i ∈ Icc lo (lo+L) ∧ bridge lo T w i ∈ Icc lo (lo+L) ∧ daughter lo T w i ∈ Icc lo (lo+L) := by
  obtain ⟨h₁,h₂⟩ := slot_bounds hT hw lo i
  unfold bridge daughter at *
  have hp := mul_pos hT hw
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith

/-- Whenever the child's current event is deeper than j, its assigned
center differs by at most one quarter-width from its ancestor's daughter. -/
theorem descendant_center {lo root T : ℝ} {w : ℕ → ℝ} (hT : 1 ≤ T) (hw : ∀ j, 0 < w j)
    {k : ℕ} (hk : 0 < k) (hS : 0 < count root T w k)
    (B E H κ : ℝ → ℝ) (hB : Continuous B) (hE : Continuous E) (hH : Continuous H) (hκ : Continuous κ)
    (l : Fin (count root T w k)) (q : Fin (2*k+1)) (j : ℕ) (hj : j < q.val/2) :
    let D := design lo root T w hw k hk hS (by linarith) B E H κ hB hE hH hκ
    |D.center l (q.val/2) q - D.center l j q| ≤ w j/4 := by
  let p := route root T w k l
  have hT₀ : 0 < T := by linarith
  have hq : q.val/2 ≤ k := by omega
  have hfit := route_lt root T w k l hq
  let D := design lo root T w hw k hk hS hT₀ B E H κ hB hE hH hκ
  have hal := all_centers_inside (lo:=lower lo T w p (q.val/2)) hT₀ (hw (q.val/2)) (⟨p (q.val/2),hfit⟩ : Fin _)
  have hin : D.center l (q.val/2) q ∈ nodeInterval lo root T w p (q.val/2) := by
    unfold ScoreDesign.center
    split_ifs <;> first | exact hal.1 | exact hal.2.1 | exact hal.2.2
  have hdesc := branch_nested (rootLo:=lo) hT hw k l (Nat.succ_le_of_lt hj) hq hin
  rw [next_interval] at hdesc
  have anc : D.center l j q = D.daughter l j := by
    simp [ScoreDesign.center,show j≠k by omega,show q.val ≠ 2*j by omega,show q.val ≠ 2*j+1 by omega]
  change |D.center l (q.val/2) q - D.center l j q| ≤ _
  rw [anc,abs_le]
  change D.daughter l j-w j/4 ≤ D.center l (q.val/2) q ∧ D.center l (q.val/2) q ≤
    D.daughter l j+w j/4 at hdesc
  constructor <;> linarith [hdesc.1,hdesc.2]

end Packing
namespace ScoreDesign

/-- Calibrating only the actual position at the deepest site is sufficient
for all the real spatial gates of the core. -/
theorem Core.of_calibration {k S : ℕ} (D : ScoreDesign k S) (u : Input 1) (l : Fin S)
    (lane : ℝ) (x : ArmTimes k)
    (hpos : ∀ q, |position u (x q)-D.center l (q.val/2) q| ≤ D.width (q.val/2)/4)
    (hancestor : ∀ (q : Fin (2*k+1)) j, j < q.val/2 →
      |D.center l (q.val/2) q-D.center l j q| ≤ D.width j/4)
    (hmono : ∀ i j, i ≤ j → j ≤ k → D.width j ≤ D.width i)
    (hvel : ∀ q, |velocity u (x q)-lane| ≤ D.velocityWidth)
    (hmarker : ∀ j : Fin k, position u (atLabel x (2*j.val)) + velocity u (atLabel x (2*j.val)) =
      D.marker l j.val+lane)
    (hbridge : ∀ j : Fin k, velocity u (atLabel x (2*j.val+1)) = lane) :
    D.Core u l lane x := by
  have my (q : Fin (2*k+1)) (j : ℕ) (hj : j ≤ q.val/2) :
      |position u (x q)-D.center l j q| ≤ D.width j := by
    have hk : q.val/2 ≤ k := by omega
    rcases hj.eq_or_lt with h | h
    · rw [h]
      linarith [hpos q,D.width_pos _ hk]
    have htri := abs_sub_le (position u (x q)) (D.center l (q.val/2) q) (D.center l j q)
    linarith [hpos q,hancestor q j h,hmono j (q.val/2) hj hk,D.width_pos _ (hj.trans hk)]
  refine ⟨fun q => my q 0 (Nat.zero_le _),hvel,?_,?_⟩
  · intro j; rw [hmarker j,hbridge j]; ring
  · intro q j hj; apply my; omega

end ScoreDesign
end PredictiveMemory.CubicExperiment
