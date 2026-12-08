import PredictiveMemory.BUpperEmptyCells
import PredictiveMemory.BUpperTestCertificate

/-! Actual chord weights along the estimated test path. Only times strictly
before the observation enter the interior and prestart support arguments. -/
noncomputable section
open Set Finset MeasureTheory Metric Real
open scoped NNReal Topology
namespace PredictiveMemory.Cubic
variable {n D q B : ℕ} {P : Ensemble n 1} {δ : ℝ} {T : ℝ≥0} {a b : Past 1 T}

def feedbackAtoms (lib : ChordLibrary P δ a b) (z : ℝ≥0 → State lib.J) (s : ℝ) : State lib.N :=
  lib.weights (z s.toNNReal)

theorem feedbackAtoms_continuous (lib : ChordLibrary P δ a b) (z : ℝ≥0 → State lib.J) (hz : Continuous z) :
    Continuous (feedbackAtoms lib z) := lib.regular.continuous.comp (hz.comp continuous_real_toNNReal)

theorem estimated_support (lib : ChordLibrary P δ a b) (u : Input 1) (z : ℝ≥0 → State lib.J) {t : ℝ≥0}
    (early : ∀ s < t, dist (z s) (testVector P lib.query u s) < δ) (s : ℝ≥0) (hs : s < t)
    (j : Fin lib.N) (hj : 0 < feedbackAtoms lib z s j) (ξ : Observation 1) :
    |test P ξ (currentHistory u s)-test P ξ (lib.history j)| ≤ 10*δ := by
  rw [abs_sub_comm]
  apply lib.support _ (z s) (fun k => (dist_le_pi_dist _ _ k).trans (early s hs).le) j _ ξ
  simpa only [feedbackAtoms,Real.toNNReal_coe] using hj

theorem averaged_entry_support (lib : ChordLibrary P δ a b) (hδ : 0 ≤ δ) (u : Input 1) (z : ℝ≥0 → State lib.J)
    {t entry : ℝ≥0} (early : ∀ s < t, dist (z s) (testVector P lib.query u s) < δ) (ht : entry ≤ t)
    {lo : ℝ} (hlo : 0 ≤ lo) (hle : lo ≤ entry) (speed : 6400*sqrt n*((entry:ℝ)-lo) ≤ δ)
    (gate : ℝ → ℝ) (j : Fin lib.N) (hj : 0 < averageAtoms gate (feedbackAtoms lib z) lo entry j) (ξ : Observation 1) :
    |test P ξ (currentHistory u entry)-test P ξ (lib.history j)| ≤ 12*δ := by
  obtain ⟨s,hs,hj⟩ := averageAtoms_support hle gate (feedbackAtoms lib z) (fun _ _ i => lib.nonneg _ i) j hj
  let S : ℝ≥0 := ⟨s,hlo.trans hs.1⟩
  have hS : S < entry := hs.2
  have d := estimated_support lib u z early S (lt_of_lt_of_le hS ht) j hj ξ
  have e := current_test_speed P u S entry hS.le ξ
  have m := mul_le_mul_of_nonneg_left (sub_le_sub_left hs.1 (entry:ℝ)) (show 0 ≤ 6400*sqrt n by positivity)
  rw [abs_sub_comm] at e
  apply (abs_sub_le _ (test P ξ (currentHistory u S)) _).trans
  change _ ≤ 6400*sqrt n*((entry:ℝ)-s) at e
  linarith only [d,e,m,speed,hδ]

def restHistory : History 1 := currentHistory (inputOf (constantSignal (⟨0,zero_mem_cube 1⟩ : Control 1))) 0

theorem rest_history_eq (u : Input 1) : currentHistory u 0 = restHistory := by
  unfold restHistory currentHistory
  congr 1
  apply Quotient.sound
  change _ =ᵐ[volume.restrict (Icc (0:ℝ) (0:ℝ))] _
  simp [Filter.EventuallyEq]

theorem reached_rest (P : Ensemble n 1) (i : Fin P.population) : (jointReached P restHistory i).val=0 :=
  (P.unit i).initial ..

theorem initial_entry_support (lib : ChordLibrary P δ a b) (hδ : 0 ≤ δ) (u : Input 1)
    (j : Fin lib.N) (hj : 0 < lib.exactWeights restHistory j) (ξ : Observation 1) :
    |test P ξ (currentHistory u 0)-test P ξ (lib.history j)| ≤ 12*δ := by
  rw [rest_history_eq,abs_sub_comm]
  apply (lib.support restHistory _ (fun _ => by simpa using hδ) j hj ξ).trans
  linarith

namespace WindowTables
variable {lib : ChordLibrary P δ a b} {feat : WindowFeatures lib D} {bank : PulseBank} {h W σ : ℝ}

theorem coarse_actual (S : WindowTables (B:=B) (q:=q) feat bank h W σ) (hσ : 0 ≤ σ)
    (slot : CoarseSlot B) (x : State (registerCount q B D)) (u : Input 1) (entry d : ℝ≥0) (hd : (d:ℝ) ≤ 1)
    (recorded : ∀ i v (hv : (i::v).length ≤ q), |x (coarseAddress slot (encodeWord (i::v) hv)) -
      wordMoment (inputRep u) (fun _ => 1) entry (i::v) ((d:ℝ)+entry)| ≤ (i::v).length*S.wordTolerance) :
    ∀ k, 0 < S.coarse.weight ((d:ℝ),coarseRegisterView slot x) k → ∀ w : List (Fin 3), w.length<q →
      |wordMoment (inputRep (Upper.shiftInput u entry)) (fun _ => 1) 0 w d -
       wordMoment (inputRep (coarseInput (S.coarse.program k) d)) (fun _ => 1) 0 w d| ≤ σ := by
  intro k hk w hw
  cases w with
  | nil => simpa [wordMoment] using hσ
  | cons i v =>
    have e := S.coarseAcc slot (inputRep u) entry d ⟨d.2,hd⟩ x recorded k hk (i::v) (by simp) hw.le
    rw [coarse_word_rescale,abs_sub_comm]
    have a := wordMoment_shift u entry (fun _ => 1) (i::v) d.coe_nonneg
    simpa only [a,add_comm (entry:ℝ) d] using e

/-- The stored data at a group snapshot represent the true measurable input
on this cell, including when the observation stops before its right edge. -/
theorem observed_cell (S : WindowTables (B:=B) (q:=q) feat bank h W σ)
    (rule : PhysicalWordRule n q bank δ) (mass : ∀ w : List (Fin 2), w.length ≤ q → bank.mass w ≤ W)
    (hq : 0 < q) (hδ : 0 ≤ δ) (hσ : 0 < σ) (hW : 0 ≤ W) (hh : h ≤ 1) (short : 40*h ≤ pulseRange n/8)
    (i : Fin B) (y : GroupArguments B q D) (slot : CoarseSlot B) (x : State (registerCount q B D))
    (ycoarse : (y i).2.1=coarseRegisterView slot x)
    (u : Input 1) (z : ℝ≥0 → State lib.J) (hz : Continuous z) (time entry d : ℝ≥0)
    (early : ∀ s < time, dist (z s) (testVector P lib.query u s) < δ) (stop : entry+d ≤ time)
    (hd : d=durationNN (y i).1) (hdh : (d:ℝ) ≤ h)
    (π₀ : State lib.N) (hn₀ : ∀ j, 0 ≤ π₀ j) (hs₀ : ∑ j,π₀ j=1)
    (hstart : ∀ j, 0 < π₀ j → ∀ ξ, |test P ξ (currentHistory u entry)-test P ξ (lib.history j)| ≤ 12*δ)
    (prestart : dist (y i).2.2.1 (momentTable feat.feature π₀) ≤ S.start.radius)
    (detail : ∀ w : List (Fin 3), ∀ hw : w.length=q, ∀ k,
      |((y i).2.2.2 (encodeWord w hw.le)) k -
        wordMoment (inputRep u) (fun s => momentTable feat.feature (feedbackAtoms lib z s) k) entry w ((entry:ℝ)+d)| ≤ S.detail.radius)
    (coarse : ∀ i v (hv : (i::v).length ≤ q), |x (coarseAddress slot (encodeWord (i::v) hv)) -
      wordMoment (inputRep u) (fun _ => 1) entry (i::v) ((d:ℝ)+entry)| ≤ (i::v).length*S.wordTolerance) :
    HistoryRow.variation (S.cellCorrection i y) ≤ cellVariation q h W ∧ ∀ ξ,
      |test P ξ (appendBlock (currentHistory u entry) ⟨d,Upper.shiftInput u entry⟩) -
        (HistoryRow.read (HistoryRow.push (S.cellMix i y) [(1,currentHistory u entry)]) (test P ξ) +
         HistoryRow.read (S.cellCorrection i y) (test P ξ))| ≤ correctionCharge n q h δ W σ := by
  let p := feedbackAtoms lib z
  have hc := feedbackAtoms_continuous lib z hz
  have hi (j s t) := ((continuous_apply j).comp hc).intervalIntegrable (μ:=volume) s t
  refine S.cell_accuracy rule mass hq hδ hσ hW i y (currentHistory u entry) (Upper.shiftInput u entry) d hd hdh (by linarith only [hdh,short])
    (fun s => p (entry+s)) (fun j s t => ((continuous_apply j).comp (hc.comp (continuous_const.add continuous_id))).intervalIntegrable ..)
    (fun s _ => ⟨lib.nonneg _,lib.probability _⟩) ?_ π₀ hn₀ hs₀ hstart prestart ?_ ?_
  · intro s hs j hp ξ
    let v : ℝ≥0 := ⟨s,hs.1⟩
    have hvt : entry+v<time := lt_of_lt_of_le (add_lt_add_right (show v<d from hs.2) _) stop
    rw [test_current_cell P u entry d s (Ico_subset_Icc_self hs) ξ]
    exact (estimated_support lib u z early (entry+v) hvt j hp ξ).trans (by linarith only [hδ])
  · intro w hw
    rw [integratedAtoms_shift u entry p w d.coe_nonneg]
    apply (dist_pi_le_iff S.detail.radius_pos.le).mpr
    intro k
    rw [Real.dist_eq,←integratedAtoms_feature (inputRep u) p hi]
    exact detail w hw k
  · rw [ycoarse]
    exact S.coarse_actual hσ.le slot x u entry d (hdh.trans hh) coarse

end WindowTables
end PredictiveMemory.Cubic
