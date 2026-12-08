import PredictiveMemory.BUpperPrestart
import PredictiveMemory.BUpperFeedback

/-! The actual recorder's finite test error is a continuous first-error
certificate. Its coordinate for a zero-duration observation is the required
physical readout at every time, for each measurable arriving input. -/
noncomputable section
open Set Filter Metric Real
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

theorem current_test_lipschitz {n : ℕ} (P : Ensemble n 1) (u : Input 1) (τ : Observation 1) :
    LipschitzWith ⟨6400*sqrt n,by positivity⟩ (fun s : ℝ≥0 => test P τ (currentHistory u s)) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rcases le_total s t with h|h
  · simpa only [Real.dist_eq,NNReal.dist_eq,abs_of_nonpos (sub_nonpos.mpr (show (s:ℝ) ≤ t from h)),neg_sub] using current_test_speed P u s t h τ
  · rw [dist_comm,dist_comm s t]
    simpa only [Real.dist_eq,NNReal.dist_eq,abs_of_nonpos (sub_nonpos.mpr (show (t:ℝ) ≤ s from h)),neg_sub] using current_test_speed P u t s h τ

theorem nonnegative_path_continuous {r : ℕ} {F : ℝ → State r → State r} {init : State r} {x : ℝ → State r}
    (hx : ∀ T, MeasurableODE.Path F init T x) : Continuous (fun t : ℝ≥0 => x t) := by
  rw [continuous_iff_continuousAt]
  intro t
  let T := t+1
  let clipTime := projIcc 0 (T:ℝ) T.2
  have hloc : Continuous (fun s : ℝ≥0 => x (clipTime (s:ℝ)).val) :=
    (continuousOn_iff_continuous_restrict.mp (hx T).continuousOn).comp (continuous_projIcc.comp NNReal.continuous_coe)
  apply hloc.continuousAt.congr_of_eventuallyEq
  have ht : t < T := by dsimp [T]; simp
  filter_upwards [Iio_mem_nhds ht] with s hs
  exact (congrArg (fun a : Icc (0:ℝ) T => x a.val) (projIcc_of_mem T.2 ⟨s.2,(show s ≤ T from hs.le)⟩)).symm

def testVector {n J : ℕ} (P : Ensemble n 1) (queries : Fin J → Observation 1) (u : Input 1) (s : ℝ≥0) : State J :=
  fun j => test P (queries j) (currentHistory u s)

theorem testVector_continuous {n J : ℕ} (P : Ensemble n 1) (queries : Fin J → Observation 1) (u : Input 1) :
    Continuous (testVector P queries u) := continuous_pi fun i => (current_test_lipschitz P u (queries i)).continuous

theorem testVector_present {n J : ℕ} (P : Ensemble n 1) (queries : Fin J → Observation 1)
    (j : Fin J) (hj : (queries j).2=0) (u : Input 1) (t : ℝ≥0) :
    testVector P queries u t j = output P u t := by
  simp only [testVector,test,currentHistory,hj,cutOutput_history_zero]

/-- Close the scalar handoff feedback loop for a concrete regular schedule.
The only cell premise concerns that same solution of the actual recorder
equation, including its clipped lookup arguments and its own actual weights. -/
theorem feedback_test_certificate {n q B D h : ℕ} {P : Ensemble n 1} {T : ℝ≥0} {a b : Past 1 T} {δ R : ℝ}
    (lib : ChordLibrary P δ a b) (feature : Fin D → Fin lib.N → ℝ) (hR : 0 ≤ R)
    (phase : ℝ → Control h) (hp : LocallyLipschitz phase) (gate decay : Control h → State (registerCount q B D))
    (hg : LocallyLipschitz gate) (hd : LocallyLipschitz decay)
    (estimate : Control h × State (registerCount q B D) → State lib.J) (he : LocallyLipschitz estimate)
    (summary : Control h × State (registerCount q B D) → State (registerCount q B D)) (hs : LocallyLipschitz summary)
    (init : State (registerCount q B D))
    (step : ∀ (u : Input 1) (x : ℝ → State (registerCount q B D)),
      let f := recorderVelocity phase R (wordForcing gate (fun y => momentTable feature (lib.weights (estimate y))) summary) decay
      (∀ T, MeasurableODE.Path (fun s y => f s y ((inputRep u).val s)) init T x) →
      let z := fun s : ℝ≥0 => estimate (phase s,clipRegister R (x s))
      ∀ t : ℝ≥0, (∀ s < t, dist (z s) (testVector P lib.query u s) < δ) →
        dist (z t) (testVector P lib.query u t) < δ) :
    ∃ Z : Predictor (registerCount q B D+1) 1, ∀ u, ∃ e : ℝ≥0 → ℝ, Continuous e ∧
      (∀ t : ℝ≥0, |Z.readout (Z.trajectory u t) - output P u t| ≤ e t) ∧
      ∀ t, (∀ s < t, e s < δ) → e t < δ := by
  obtain ⟨j,hj⟩ := lib.present
  let z := fun (s : ℝ) (x : State (registerCount q B D)) => estimate (phase s,clipRegister R x)
  have hz : Continuous (fun p : ℝ × State (registerCount q B D) => z p.1 p.2) :=
    he.continuous.comp ((hp.continuous.comp continuous_fst).prodMk ((clipRegister_lipschitz R).continuous.comp continuous_snd))
  obtain ⟨Z,X,_,hpath,_,hread⟩ := word_predictor lib feature hR hp hg hd estimate he summary hs init
    (fun s x => z s x j) ((continuous_apply j).comp hz)
  refine ⟨Z,fun u => ⟨fun t => dist (z t (X u t)) (testVector P lib.query u t),?_,?_,step u (X u) (hpath u)⟩⟩
  · exact (hz.comp (NNReal.continuous_coe.prodMk (nonnegative_path_continuous (hpath u)))).dist (testVector_continuous P lib.query u)
  · intro t
    rw [hread,←testVector_present P lib.query j hj u t]
    exact dist_le_pi_dist (z t (X u t)) (testVector P lib.query u t) j

end PredictiveMemory.Cubic
