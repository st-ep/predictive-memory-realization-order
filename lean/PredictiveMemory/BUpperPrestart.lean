import PredictiveMemory.BUpperDetailedSlot
import PredictiveMemory.UpperChain

/-! Moving a chord-weighted prestart sample to the true cell entry costs one
additional handoff tolerance for every future test at once. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

def currentHistory {m : ℕ} (u : Input m) (s : ℝ≥0) : History m := ⟨s,historyOf s u⟩

/-- All tests have a common speed bound along a physical input, independent
of the number of units and the length of the future. -/
theorem current_test_speed {n : ℕ} (P : Ensemble n 1) (u : Input 1)
    (s t : ℝ≥0) (hst : s ≤ t) (τ : Observation 1) :
    |test P τ (currentHistory u s) - test P τ (currentHistory u t)| ≤
      6400 * Real.sqrt n * ((t:ℝ)-s) := by
  have htime : 0 ≤ (t:ℝ)-s := sub_nonneg.mpr (show (s:ℝ) ≤ t from hst)
  have hreach (U : NormalizedUnit n 1) (a : ℝ≥0) :
      LowerPulse.reached U (historyOf a u) = U.trajectory 0 (zero_mem_cube n) u a := by
    simpa only [Upper.concat_shift] using (LowerPulse.concat_at_cut U a (historyOf a u) (Upper.shiftInput u a)).symm
  have hd : dist (endpoints P (currentHistory u s)) (endpoints P (currentHistory u t)) ≤ 40*((t:ℝ)-s) := by
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    let U := P.unit i
    let X := U.trajectory 0 (zero_mem_cube n) u
    have hK (r : ℝ) (hr : r ∈ Icc (0:ℝ) t) : X r ∈ cube n :=
      U.invariant u _ ⟨r,hr.1⟩ (by change U.trajectory 0 _ u 0 ∈ cube n; rw [U.initial]; exact zero_mem_cube _) (U.solves _ _ _ _)
    have h := (Upper.path_lipschitz U (T:=t) (U.solves 0 (zero_mem_cube n) u t) hK).dist_le_mul
      (x:=(s:ℝ)) ⟨s.2,hst⟩ (y:=(t:ℝ)) ⟨t.2,le_rfl⟩
    change dist (LowerPulse.reached U (historyOf s u)) (LowerPulse.reached U (historyOf t u)) ≤ _
    rw [hreach,hreach]
    norm_num [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (show (s:ℝ) ≤ t from hst))] at h ⊢
    exact h
  have hh := test_difference P _ _ (show 0 ≤ 40*((t:ℝ)-s) by positivity) hd τ.1 τ.2
  exact hh.trans_eq (by ring)

/-- A single node selected anywhere on the strip represents cell entry within
eleven tolerances, simultaneously for every future including long holds. -/
theorem prestart_node_support {n : ℕ} {P : Ensemble n 1} {δ : ℝ} {T : ℝ≥0} {a b : Past 1 T}
    (lib : ChordLibrary P δ a b) (u : Input 1) {s t : ℝ≥0} (hst : s ≤ t)
    (hspeed : 6400*Real.sqrt n*((t:ℝ)-s) ≤ δ) (z : State lib.J)
    (hz : ∀ j, |z j-test P (lib.query j) (currentHistory u s)| ≤ δ)
    (i : Fin lib.N) (hi : 0 < lib.weights z i) (τ : Observation 1) :
    |test P τ ⟨T,chordPast a b (lib.parameter i)⟩ - test P τ (currentHistory u t)| ≤ 11*δ := by
  apply (abs_sub_le _ (test P τ (currentHistory u s)) _).trans
  linarith only [lib.support _ z hz i hi τ,(current_test_speed P u s t hst τ).trans hspeed]

/-- Atom vector actually averaged on the prestart strip. -/
def averageAtoms {N : ℕ} (gate : ℝ → ℝ) (weights : ℝ → State N) (a b : ℝ) : State N :=
  fun i => ∫ s in a..b, gate s * weights s i

theorem averageAtoms_probability {N : ℕ} {a b : ℝ} (hab : a ≤ b) (gate : ℝ → ℝ) (g : ℝ → State N)
    (hc : ContinuousOn gate (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hn : ∀ s ∈ Icc a b, 0 ≤ gate s) (hp : (∫ s in a..b, gate s) = 1)
    (hw : ∀ s ∈ Icc a b, ∀ i, 0 ≤ g s i) (hs : ∀ s ∈ Icc a b, ∑ i, g s i = 1) :
    (∀ i, 0 ≤ averageAtoms gate g a b i) ∧ ∑ i, averageAtoms gate g a b i = 1 := by
  have hI i : IntervalIntegrable (fun s => gate s * g s i) volume a b :=
    (hc.mul ((continuous_apply i).comp_continuousOn hg)).intervalIntegrable_of_Icc hab
  refine ⟨fun i => intervalIntegral.integral_nonneg hab (fun s hi => mul_nonneg (hn s hi) (hw s hi i)),?_⟩
  unfold averageAtoms
  rw [← intervalIntegral.integral_finset_sum (fun i _ => hI i), ← hp]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro s hh
  change ∑ i, gate s * g s i = gate s
  rw [← Finset.mul_sum,hs s hh,mul_one]

/-- Positive mass in a prestart average came from an instant strictly before
the cell entry. No endpoint accuracy premise is used. -/
theorem averageAtoms_support {N : ℕ} {a b : ℝ} (hab : a ≤ b) (gate : ℝ → ℝ) (g : ℝ → State N)
    (hw : ∀ s ∈ Ico a b, ∀ i, 0 ≤ g s i) (i : Fin N) (hi : 0 < averageAtoms gate g a b i) :
    ∃ s ∈ Ico a b, 0 < g s i := by
  by_contra! hm
  have hzero : (fun s => gate s * g s i) =ᵐ[volume.restrict (uIoc a b)] (fun _ => (0:ℝ)) := by
    rw [uIoc_of_le hab]
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc,
      ae_restrict_of_ae ((volume:Measure ℝ).ae_ne b)] with s hs hsb
    have hmem : s ∈ Ico a b := ⟨hs.1.le,lt_of_le_of_ne hs.2 hsb⟩
    simp [le_antisymm (hm s hmem) (hw s hmem i)]
  have hz : averageAtoms gate g a b i = 0 := by
    unfold averageAtoms
    rw [Filter.EventuallyEq,ae_restrict_iff' measurableSet_uIoc] at hzero
    rw [intervalIntegral.integral_congr_ae hzero,intervalIntegral.integral_zero]
  exact hi.ne' hz

end PredictiveMemory.Cubic
