import PredictiveMemory.BUpperUniformSamples
import PredictiveMemory.BUpperLibrary

/-! Every labelled sample of a differential word asks one common physical
future after the cut. Concatenation is proved on the measurable input quotient. -/
noncomputable section
open Set Finset Metric
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

def prependObservation {m : ℕ} (b : Upper.Block m) (τ : Observation m) : Observation m :=
  (concat b.duration (historyOf b.duration b.input) τ.1, b.duration+τ.2)

def unitTest {n m : ℕ} (U : NormalizedUnit n m) (x : Control n) (τ : Observation m) : ℝ :=
  U.readout (U.trajectory x.val x.2 τ.1 τ.2)

theorem unitTest_prepend {n m : ℕ} (U : NormalizedUnit n m) (x : Control n) (b : Upper.Block m)
    (τ : Observation m) : unitTest U x (prependObservation b τ) = unitTest U (Upper.advance U b x) τ := by
  let u := concat b.duration (historyOf b.duration b.input) τ.1
  let X := U.trajectory x.val x.2 u
  let y := Upper.advance U b x
  have hcut : X b.duration = y.val :=
    LowerPulse.unit_endpoint_unique U ((U.initial ..).trans (U.initial ..).symm) (by change U.trajectory x.val x.2 u 0 ∈ cube n; rw [U.initial]; exact x.2)
      ((U.solves x.val x.2 u b.duration).congr_input (concat_history_ae b.duration b.input τ.1)) (U.solves x.val x.2 b.input b.duration)
  let Z := fun s : ℝ => X (s+b.duration)
  have hz : Z 0 = y.val := by simpa [Z] using hcut
  have h := LowerPulse.unit_endpoint_unique (T:=τ.2) U (x:=Z) (y:=U.trajectory y.val y.2 τ.1)
    (hz.trans (U.initial ..).symm) (hz ▸ y.2)
    (LowerPulse.solves_after_cut (U.solves x.val x.2 u) τ.2) (U.solves y.val y.2 τ.1 τ.2)
  simpa only [unitTest,prependObservation,NNReal.coe_add,Z,X,u,y,add_comm (τ.2:ℝ)] using congrArg U.readout h

def jointTest {n m : ℕ} (P : Ensemble n m) (x : Fin P.population → Control n) (τ : Observation m) : ℝ :=
  ∑ i, P.weight i * unitTest (P.unit i) (x i) τ

def jointReached {n m : ℕ} (P : Ensemble n m) (c : History m) (i : Fin P.population) : Control n :=
  ⟨LowerPulse.reached (P.unit i) c.2,LowerPulse.reached_mem _ _⟩

theorem jointTest_reached {n m : ℕ} (P : Ensemble n m) (c : History m) (τ : Observation m) :
    jointTest P (jointReached P c) τ = test P τ c :=
  (LowerPulse.cutOutput_eq_weighted_future P c.1 c.2 τ.1 τ.2).symm

def PulseBank.block (A : PulseBank) (l : Fin 2) (i : Fin A.N) : Upper.Block 1 :=
  ⟨A.duration i,inputOf (constantSignal (probeInput l))⟩

def PulseBank.query (A : PulseBank) : List (Fin 2) → (Observation 1 → ℝ) → Observation 1 → ℝ
  | [],f,τ => f τ
  | j::w,f,τ => ∑ l : Fin 2, ∑ i : Fin A.N, (probeSign j l*A.weight i)*
      A.query w (fun μ => f (prependObservation (A.block l i) μ)) τ

theorem PulseBank.query_distance (A : PulseBank) (w : List (Fin 2)) (τ : Observation 1)
    (f g : Observation 1 → ℝ) {E : ℝ} (he : ∀ μ, |f μ - g μ| ≤ E) :
    |A.query w f τ - A.query w g τ| ≤ A.mass w * E := by
  induction w generalizing f g with
  | nil => simpa [query,mass] using he τ
  | cons j w ih =>
    simp only [query,mass,←Finset.sum_sub_distrib,←mul_sub,Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply Finset.sum_le_sum
    intro l _
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih _ _ fun μ => he _) (abs_nonneg _)

theorem PulseBank.query_combination (A : PulseBank) {N : ℕ} (w : List (Fin 2)) (τ : Observation 1)
    (p : Fin N → ℝ) (f : Fin N → Observation 1 → ℝ) :
    A.query w (fun μ => ∑ i, p i * f i μ) τ = ∑ i, p i * A.query w (f i) τ := by
  induction w generalizing f with
  | nil => rfl
  | cons j w ih =>
    simp only [query]
    simp_rw [ih (fun a μ => f a (prependObservation _ μ))]
    simp_rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    ring

def terminalTest {n : ℕ} (U : NormalizedUnit n 1) (τ : Observation 1) (z : Upper.CState n) : ℂ :=
  unitTest U (Upper.project (fun i => (z i).re)) τ

theorem terminalTest_real {n : ℕ} (U : NormalizedUnit n 1) (τ : Observation 1) (x : Control n) :
    terminalTest U τ (Upper.complexify x.val) = (unitTest U x τ : ℂ) := by
  change ((unitTest U (Upper.project x.val) τ:ℝ):ℂ) = _
  rw [Upper.project_fix]

theorem PulseBank.word_as_query (A : PulseBank) {n : ℕ} (U : NormalizedUnit n 1) (τ : Observation 1)
    (w : List (Fin 2)) (x : Control n) :
    A.word U (terminalTest U τ) w x = (A.query w (unitTest U x) τ : ℂ) := by
  induction w generalizing x with
  | nil => exact terminalTest_real U τ x
  | cons j w ih =>
    simp only [word,sample,query,Complex.ofReal_sum,Complex.ofReal_mul,ih]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    exact congrArg (fun f => A.query w f τ) (funext fun μ => (unitTest_prepend U x (A.block l i) μ).symm)

end PredictiveMemory.Cubic
