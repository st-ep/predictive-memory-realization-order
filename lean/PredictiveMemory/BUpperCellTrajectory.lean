import PredictiveMemory.BUpperSnapshotCell
import PredictiveMemory.BUpperSlotCyclesSample
import PredictiveMemory.BUpperTunedWindow

/-! Simultaneous physical cell and register accuracy at every stored group
snapshot. All entry samples are computed by the running recorder itself. -/
noncomputable section
open Set Metric Real MeasureTheory Finset
open scoped NNReal Topology
namespace PredictiveMemory.Cubic.WindowTables
variable {B q D n : ℕ} {P : Ensemble n 1} {δ h W σ : ℝ} {T : ℝ≥0} {a b : Past 1 T}
  {lib : ChordLibrary P δ a b} {feat : WindowFeatures lib D} {bank : PulseBank}
  (S : WindowTables (B:=B) (q:=q) feat bank h W σ)
open Schedule.Grid

theorem snapshot_cells (A : S.TunedWindow) (rule : PhysicalWordRule n q bank δ)
    (mass : ∀ w : List (Fin 2), w.length ≤ q → bank.mass w ≤ W) (hq : 0 < q) (hδ : 0 ≤ δ)
    (hσ : 0 < σ) (hW : 0 ≤ W) (short : 40*h ≤ pulseRange n/8)
    {K F : ℝ} (hK : 0 ≤ K) (hF : 0 ≤ F)
    {mom : Clock q B D × State (registerCount q B D) → State D}
    {summary : Clock q B D × State (registerCount q B D) → State (registerCount q B D)}
    {u : Input 1} {X : ℝ → State (registerCount q B D)}
    (hx : A.G.RecorderPath K F A.R mom summary u (initialRegisters (momentTable feat.feature (lib.exactWeights restHistory))) X)
    (hres : ∀ i t, 0 ≤ t → exp (-F)*|X t i| ≤ A.e)
    (z : ℝ≥0 → State lib.J) (hz : Continuous z)
    (source : ∀ s, 0 ≤ s → momentTable feat.feature (feedbackAtoms lib z s)=mom (A.G.clockPhase K F s,clipRegister A.R (X s)))
    (j : Fin 3) (k : ℕ) (t : ℝ≥0) (ht : (t:ℝ) ∈ Icc (A.G.start j k) (A.G.start j k+2*A.G.H))
    (early : ∀ s < t, dist (z s) (testVector P lib.query u s) < δ) (g : Fin (2*B)) (i : Fin B) :
    let y := A.G.groupPath K F A.R X j g (A.G.snapshotTime j k g t)
    let c := currentHistory u (A.G.cut j k t (cell g i))
    HistoryRow.variation (S.cellCorrection i y) ≤ cellVariation q h W ∧ ∀ ξ,
      |test P ξ (appendBlock c (A.G.actualBlock j k t u (cell g i))) -
        (HistoryRow.read (HistoryRow.push (S.cellMix i y) [(1,c)]) (test P ξ)+
         HistoryRow.read (S.cellCorrection i y) (test P ξ))| ≤ correctionCharge n q h δ W σ := by
  apply A.G.snapshot_cell_core S rule mass hq hδ hσ hW A.h_eq short A.R_one hK hF A.e_pos.le A.word A.detail hx hres z hz source j k t ht early g i
  intro hd
  let p := feedbackAtoms lib z
  let π₀ := lib.exactWeights restHistory
  let cs := A.G.cellStart j k g i
  let s := A.G.snapshotTime j k g t
  let entry := A.G.cut j k t (cell g i)
  have info := A.G.positive_snapshot j k g i t ht hd
  have pcont := feedbackAtoms_continuous lib z hz
  have pnonneg (t j) : 0 ≤ p t j := lib.nonneg _ _
  have psum (t) : ∑ i,p t i=1 := lib.probability _
  have pp : (∀ i,0 ≤ π₀ i) ∧ ∑ i,π₀ i=1 := ⟨lib.nonneg _,lib.probability _⟩
  have prob := A.G.entry_probability j k g i p pcont pnonneg psum π₀ pp
  refine ⟨A.G.cellEntryAtoms j k g i p π₀,prob.1,prob.2,?_,?_⟩
  · intro l hpos ξ
    have ec : (entry:ℝ)=cs := info.1
    by_cases hz : cs=0
    · have v : entry=0 := NNReal.eq (ec.trans hz)
      change |test P ξ (currentHistory u entry)-_| ≤ _
      rw [v]
      apply initial_entry_support lib hδ u l _ ξ
      simpa only [cellEntryAtoms,show A.G.cellStart j k g i=0 from hz,if_true] using hpos
    · have cs0 : 0 < cs := lt_of_le_of_ne (ec ▸ entry.coe_nonneg) (Ne.symm hz)
      have slo := A.G.sample_nonnegative j k g i cs0
      have bound := A.prestart_motion
      apply averaged_entry_support lib hδ u z early (entry:=entry) (show (entry:ℝ) ≤ (t:ℝ) from min_le_left ..) (lo:=cs-2*A.G.r) slo
        (by linarith only [A.G.r_pos,ec]) (by rw [ec];convert bound using 1 <;> ring) (A.G.prestart j (Schedule.Grid.detail g i)) l _ ξ
      rw [ec]
      simpa only [cellEntryAtoms,if_neg (show A.G.cellStart j k g i≠0 from hz)] using hpos
  · have recorded :=  A.G.sample_recorded feat.feature feat.bounded p pcont pnonneg psum π₀ pp hx A.R_one hK hF A.e_pos.le hres
        (fun s hs l => congrFun (source s hs).symm l) j k g i info.2.1.le (min_le_right ..)
    exact recorded.trans A.start

end PredictiveMemory.Cubic.WindowTables
