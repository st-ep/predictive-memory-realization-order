import PredictiveMemory.BUpperRegisterLookups
import PredictiveMemory.BUpperPricingData

/-! Choose the three positive atomic decoders, low-word coarse waveform law
and finite pulse/quadrature table before observing any arriving input. -/
noncomputable section
open Set Finset Metric Real
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

structure AtomCodec {n D : ℕ} {P : Ensemble n 1} {δ : ℝ} {T : ℝ≥0} {a b : Past 1 T}
    {lib : ChordLibrary P δ a b} (features : WindowFeatures lib D) (cap σ : ℝ) where
  radius : ℝ
  radius_pos : 0 < radius
  law : State D → State lib.N
  regular : LocallyLipschitz law
  bounded : ∀ y, (∀ i, 0 ≤ law y i) ∧ ∑ i,law y i ≤ cap
  accurate : ∀ (μ : boundedAtoms lib.N cap) (y : State D), dist y (momentTable features.feature μ.val) ≤ radius →
    ∀ τ : Observation 1, |atomRead μ.val (fun i => test P τ (lib.history i)) -
      atomRead (law y) (fun i => test P τ (lib.history i))| ≤ 2*δ*(∑ i,μ.val i)+σ

def WindowFeatures.codec {n D : ℕ} {P : Ensemble n 1} {δ : ℝ} {T : ℝ≥0} {a b : Past 1 T}
    {lib : ChordLibrary P δ a b} (feat : WindowFeatures lib D) (cap σ : ℝ) (hcap : 0 ≤ cap) (hσ : 0 < σ) :
    AtomCodec feat cap σ := Classical.choice (by
  obtain ⟨ν,hν,decode,lip,bnd,acc⟩ := feat.positive_decoder cap σ hcap hσ
  exact ⟨⟨ν,hν,decode,lip,bnd,fun μ y hy τ => by rw [abs_sub_comm]; exact acc μ y hy τ⟩⟩)

structure WindowTables {n q B D : ℕ} {P : Ensemble n 1} {δ : ℝ} {T : ℝ≥0} {a b : Past 1 T}
    {lib : ChordLibrary P δ a b} (feat : WindowFeatures lib D) (bank : PulseBank) (h W σ : ℝ) where
  start : AtomCodec feat 1 (σ/2)
  detail : AtomCodec feat (h^q) (σ/2)
  summary : AtomCodec feat ((B:ℝ)*((3:ℝ)^q*((h^q+h^q)*W))) σ
  coarse : ProgramTable q
  wordTolerance : ℝ
  wordTolerance_pos : 0 < wordTolerance
  coarseAcc : ∀ (j : CoarseSlot B) (u : RawInput 1) (a d : ℝ), d ∈ Icc (0:ℝ) 1 →
    ∀ x : State (registerCount q B D),
      (∀ i v (hv : (i::v).length ≤ q),
        |x (coarseAddress j (encodeWord (i::v) hv))-wordMoment u (fun _ => 1) a (i::v) (d+a)| ≤ (i::v).length*wordTolerance) →
      ∀ k, 0 < coarse.weight (d,coarseRegisterView j x) k → ∀ w : List (Fin 3), 0 < w.length → w.length ≤ q →
        |d^w.length*wordMoment (coarse.program k) (fun _ => 1) 0 w 1 - wordMoment u (fun _ => 1) a w (d+a)| ≤ σ
  K : ℕ
  tick : Fin K → unitInterval
  quad : Fin coarse.N → List (Fin 3) → State K
  rows : ∀ (k : Fin coarse.N) (d : ℝ≥0) (p : List (Fin 3) → State lib.N) (p₀ : State lib.N),
    (∀ w i, 0 ≤ p w i) → (∀ i, 0 ≤ p₀ i) →
    (∀ w : List (Fin 3), w.length=q → ∑ i,p w i ≤ h^q) → (∑ i,p₀ i ≤ 1) →
    let r := HistoryRow.cellRow bank lib.history p p₀ (coarse.program k) d tick (quad k) q
    HistoryRow.variation r ≤ 3^q*((h^q+(d:ℝ)^q)*W) ∧ ∀ τ : Observation 1,
      |branchSum (fun w => trueWordCorrection bank P (fun i => jointReached P (lib.history i)) p τ w -
        coarseWordCorrection bank P (fun i => jointReached P (lib.history i)) p₀ (coarseInput (coarse.program k) d) d τ w) q [] -
        HistoryRow.read r (test P τ)| ≤ 3^q*((d:ℝ)^q*(W*(6400*sqrt n)*(d:ℝ)*σ))

theorem choose_window_tables {n B D q : ℕ} {P : Ensemble n 1} {δ : ℝ} {T : ℝ≥0} {a b : Past 1 T}
    {lib : ChordLibrary P δ a b} (feat : WindowFeatures lib D) (bank : PulseBank) {h W σ : ℝ}
    (hq : 0 < q) (hh : 0 ≤ h) (hW : 0 ≤ W) (hσ : 0 < σ) (hm : ∀ w : List (Fin 2), w.length ≤ q → bank.mass w ≤ W) :
    Nonempty (WindowTables (B:=B) (q:=q) feat bank h W σ) := by
  obtain ⟨e,he,N,p,w,hr,hn,hprob,acc⟩ := coarse_slot_programs q hσ
  let coarse : ProgramTable q := ⟨N,p,w,hr,hn,hprob⟩
  obtain ⟨K,tick,r⟩ := HistoryRow.finite_cell_rows hσ
  choose quad hquad using fun k : Fin N => r (p k)
  refine ⟨⟨feat.codec _ _ zero_le_one (half_pos hσ),feat.codec _ _ (pow_nonneg hh q) (half_pos hσ),
    feat.codec _ _ (by positivity) hσ,coarse,e,he,acc,K,tick,quad,fun k d p₁ p₀ hn₁ hn₀ hmass hstart => ?_⟩⟩
  simpa only [mul_one] using hquad k P bank lib.history q hq d p₁ p₀ hn₁ hn₀ W (h^q) 1
    (fun w hw => hm w hw.le) hmass hstart

def WindowTables.laws {n q B D : ℕ} {P : Ensemble n 1} {δ : ℝ} {T : ℝ≥0} {a b : Past 1 T}
    {lib : ChordLibrary P δ a b} {feat : WindowFeatures lib D} {bank : PulseBank} {h W σ : ℝ}
    (S : WindowTables (B:=B) (q:=q) feat bank h W σ) : CellTables q lib.N D :=
  ⟨bank,S.coarse,S.K,S.tick,S.quad,lib.history,S.start.law,S.start.regular,S.detail.law,S.detail.regular,σ/40⟩

end PredictiveMemory.Cubic
