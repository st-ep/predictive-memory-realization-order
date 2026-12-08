import PredictiveMemory.BUpperPricingCells
import PredictiveMemory.BUpperChordDecoder
import PredictiveMemory.BUpperFeedback
import PredictiveMemory.BUpperTestCertificate

noncomputable section
open Real Filter Finset
open scoped NNReal
namespace PredictiveMemory.Cubic

structure WindowFeatures {n : ℕ} {P : Ensemble n 1} {δ : ℝ} {T : ℝ≥0} {a b : Past 1 T}
    (lib : ChordLibrary P δ a b) (D : ℕ) where
  feature : Fin D → Fin lib.N → ℝ
  bounded : ∀ j i, |feature j i| ≤ 1
  positive_decoder : ∀ (cap σ : ℝ), 0 ≤ cap → 0 < σ → ∃ ν : ℝ, 0 < ν ∧
    ∃ decode : State D → State lib.N, LocallyLipschitz decode ∧
      (∀ y, (∀ i, 0 ≤ decode y i) ∧ ∑ i,decode y i ≤ cap) ∧
      ∀ (μ : boundedAtoms lib.N cap) (y : State D), dist y (momentTable feature μ.val) ≤ ν →
        ∀ τ : Observation 1,
        |atomRead (decode y) (fun i => test P τ (lib.history i)) -
          atomRead μ.val (fun i => test P τ (lib.history i))| ≤ 2*δ*(∑ i,μ.val i)+σ

def WindowCertificate {n r : ℕ} (P : Ensemble n 1) (Z : Predictor r 1) (δ : ℝ) :=
  ∀ u : Input 1, ∃ e : ℝ≥0 → ℝ, Continuous e ∧
    (∀ t : ℝ≥0, |Z.readout (Z.trajectory u t)-output P u t| ≤ e t) ∧
    ∀ t, (∀ s < t,e s < δ) → e t < δ

/-- Data supplied to the actual window construction. Constants and scale
constraints are uniform over the size and members of the population. -/
def PricedWindowRecorders : Prop :=
  ∀ {n q B D : ℕ} {A Cdegree C L : ℝ}, 1 ≤ n → 2 ≤ q → L ≤ B →
  WindowPrices n q B A Cdegree C L → ∀ (bank : PulseBank), PhysicalWordRule n q bank (exp (-L)/64) →
  (∀ w : List (Fin 2), w.length ≤ q → bank.mass w ≤ (A*L^2)^q) →
  ∀ {P : Ensemble n 1} {T : ℝ≥0} {a b : Past 1 T} (lib : ChordLibrary P (exp (-L)/64) a b),
  WindowFeatures lib D → ∃ Z : Predictor (registerCount q B D+1) 1, WindowCertificate P Z (exp (-L)/64)

theorem feedback_cells_of_priced_windows (recorder : PricedWindowRecorders) : FeedbackCellEstimate := by
  intro n hn q hq
  obtain ⟨K,hK,hp⟩ := physical_word_rule n q
  obtain ⟨cut,hcut⟩ := eventually_atTop.mp hp
  obtain ⟨Cdegree,_,degree⟩ := conditional_moment_decoder n hn
  let A := max K 1
  have a1 : 1 ≤ A := le_max_right .. 
  obtain ⟨C,hC,clarge,prices⟩ := feedback_prices n q hq A a1 Cdegree cut
  refine ⟨C,hC,?_⟩
  intro L hL B hB budget P T a b lib
  have hp := prices L hL B hB budget
  obtain ⟨bank,mass,rule⟩ := hcut L (clarge.trans hL)
  obtain ⟨D,dreg,feat⟩ := degree L hp.one_le
  obtain ⟨φ,bounded,decoder⟩ := feat P T a b lib.N lib.parameter
  have modes : WindowFeatures lib D := ⟨φ,bounded,fun cap σ p s => by
    obtain ⟨ν,hν,decode,hd,pos,fit⟩ := decoder cap σ p s
    exact ⟨ν,hν,decode,hd,pos,fun μ y hy τ => fit μ y hy τ.1 τ.2⟩⟩
  have bankBound (w : List (Fin 2)) (hw : w.length ≤ q) : bank.mass w ≤ (A*L^2)^q :=
    (mass w).trans ((pow_le_pow_left₀ (mul_nonneg hK.le (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg L)) _).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le a1 (one_le_pow₀ hp.one_le)) hw))
  obtain ⟨Z,correct⟩ := recorder hn hq hB hp bank rule bankBound lib modes
  exact ⟨_,Z,hp.count D dreg,correct⟩

end PredictiveMemory.Cubic
