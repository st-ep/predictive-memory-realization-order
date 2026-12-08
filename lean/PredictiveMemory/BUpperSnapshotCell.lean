import PredictiveMemory.BUpperSnapshots
import PredictiveMemory.BUpperSlotCyclesRecords

/-! The varying-duration cell calculation on the genuine global trajectory,
with clipped words and a saved snapshot for each completed group. -/
noncomputable section
open Set Metric Real MeasureTheory Finset
open scoped NNReal Topology
namespace PredictiveMemory.Cubic.Schedule.Grid
variable {B q D n : ℕ} (G : Grid B) {P : Ensemble n 1} {δ h W σ : ℝ} {T : ℝ≥0} {a b : Past 1 T}
  {lib : ChordLibrary P δ a b} {feat : WindowFeatures lib D} {bank : PulseBank}
  (S : WindowTables (B:=B) (q:=q) feat bank h W σ)

theorem snapshot_cell_core
    (rule : PhysicalWordRule n q bank δ) (mass : ∀ w : List (Fin 2), w.length ≤ q → bank.mass w ≤ W)
    (hq : 0 < q) (hδ : 0 ≤ δ) (hσ : 0 < σ) (hW : 0 ≤ W) (hh : G.h=h) (short : 40*h ≤ pulseRange n/8)
    {K F R e : ℝ} (hR : 1 ≤ R) (hK : 0 ≤ K) (hF : 0 ≤ F) (he : 0 ≤ e)
    (ew : e+2*G.w≤S.wordTolerance) (ed : (q:ℝ)*(e+2*G.w)≤S.detail.radius)
    {mom : Clock q B D × State (registerCount q B D) → State D}
    {summary : Clock q B D × State (registerCount q B D) → State (registerCount q B D)}
    {u : Input 1} {v : State D} {X : ℝ → State (registerCount q B D)}
    (hx : G.RecorderPath K F R mom summary u (initialRegisters v) X) (hres : ∀ i t, 0 ≤ t → exp (-F)*|X t i| ≤ e)
    (z : ℝ≥0 → State lib.J) (hz : Continuous z)
    (source : ∀ s, 0 ≤ s → momentTable feat.feature (feedbackAtoms lib z s)=mom (G.clockPhase K F s,clipRegister R (X s)))
    (j : Fin 3) (k : ℕ) (t : ℝ≥0) (ht : (t:ℝ) ∈ Icc (G.start j k) (G.start j k+2*G.H))
    (early : ∀ s < t, dist (z s) (testVector P lib.query u s) < δ) (g : Fin (2*B)) (i : Fin B)
    (pre : 0 < (G.duration j (cell g i) t:ℝ) →
      ∃ π₀ : State lib.N, (∀ l,0 ≤ π₀ l) ∧ (∑ l,π₀ l)=1 ∧
      (∀ l, 0 < π₀ l → ∀ ξ, |test P ξ (currentHistory u (G.cut j k t (cell g i)))-test P ξ (lib.history l)| ≤ 12*δ) ∧
      dist ((G.groupPath K F R X j g (G.snapshotTime j k g t) i).2.2.1) (momentTable feat.feature π₀) ≤ S.start.radius) :
    let y := G.groupPath K F R X j g (G.snapshotTime j k g t)
    let c := currentHistory u (G.cut j k t (cell g i))
    HistoryRow.variation (S.cellCorrection i y) ≤ cellVariation q h W ∧ ∀ ξ,
      |test P ξ (appendBlock c (G.actualBlock j k t u (cell g i))) -
        (HistoryRow.read (HistoryRow.push (S.cellMix i y) [(1,c)]) (test P ξ)+
         HistoryRow.read (S.cellCorrection i y) (test P ξ))| ≤ correctionCharge n q h δ W σ := by
  let s := G.snapshotTime j k g t
  let y := G.groupPath K F R X j g s
  let l := cell g i
  let d := durationNN (G.duration j l t)
  let entry := G.cut j k t l
  have hdur : (y i).1=G.duration j l t := by
    change G.clockDuration K F j l (G.clockPhase K F s)=_
    rw [G.clockDuration_time]; exact G.snapshot_duration j k g i ht
  have dSnap : (G.duration j l s:ℝ)=(d:ℝ) := congrArg Subtype.val (G.snapshot_duration j k g i ht)
  have htime := G.snapshot_window j k g ht
  change HistoryRow.variation (S.cellCorrection i y) ≤ _ ∧ ∀ ξ, _ ≤ _
  rcases d.coe_nonneg.eq_or_lt with h₀|hpos
  · have yzero : (y i).1=0 := by apply Subtype.ext; rw [hdur]; exact h₀.symm
    have d0 : d=0 := NNReal.eq h₀.symm
    have zero := CellTables.correction_zero P S.laws hq i y yzero
    have vv : 0 ≤ h := hh ▸ G.h_pos.le
    refine ⟨zero.le.trans (by unfold cellVariation;positivity),fun ξ => ?_⟩
    have eq := CellTables.program_zero (P:=P) S.laws i y yzero (currentHistory u entry) ξ
    have corr := HistoryRow.read_of_variation_zero _ zero (test P ξ)
    change |test P ξ (appendBlock (currentHistory u entry) ⟨d,Upper.shiftInput u entry⟩) -
      (HistoryRow.read (HistoryRow.push ((S.laws.programLaw i).eval y) [(1,currentHistory u entry)]) (test P ξ) +
        HistoryRow.read (LawRow.eval (S.laws.correction P i) y) (test P ξ))| ≤ _
    rw [append_current,eq,corr,d0,add_zero,add_zero,sub_self,abs_zero]
    unfold correctionCharge; positivity
  · have hpos' : 0 < (G.duration j (cell g i) t:ℝ) := hpos
    have hinfo := G.positive_snapshot j k g i t ht hpos'
    obtain ⟨π₀,hn₀,hs₀,hs,hp⟩ := pre hpos'
    have start : (entry:ℝ)=G.cellStart j k g i := hinfo.1
    have within : G.cellStart j k g i ≤ s := hinfo.2.1.le
    let p := feedbackAtoms lib z
    have hm (m : Fin D) : Continuous (fun s => momentTable feat.feature (p s) m) :=
      (continuous_apply m).comp ((momentTable feat.feature).continuous.comp (feedbackAtoms_continuous lib z hz))
    have bound (s : ℝ) (m) : |momentTable feat.feature (p s) m| ≤ 1 :=
      feedback_moment_bound lib feat.feature feat.bounded _ m
    apply S.observed_cell rule mass hq hδ hσ hW (hh ▸ G.h_le) short i y (j,l) (clipRegister R (X s)) rfl u z hz t entry d early
      (G.cut_stop j k t ht l) (congrArg durationNN hdur.symm) ((G.duration_upper j l t).trans_eq hh) π₀ hn₀ hs₀ hs hp
    · intro w hw m
      cases w with
      | nil => simp at hw;omega
      | cons b v =>
        have hh := G.detail_recorded hx hR hK hF he hres j k g i within (min_le_right ..) m _ (hm m).intervalIntegrable
          (fun s hs => congrFun (source s hs) m) (fun s _ => bound s m) b v hw.le
        dsimp only at hh; rw [←start,show (G.duration j (cell g i) s:ℝ)=(d:ℝ) from dSnap] at hh
        exact hh.trans (by rw [hw];exact ed)
    · intro b v hw
      have H := G.coarse_recorded hx hR hK hF he hres j k g i within htime.2 b v hw
      dsimp only at H;rw [←start,show (G.duration j (cell g i) s:ℝ)=(d:ℝ) from dSnap] at H
      exact H.trans (mul_le_mul_of_nonneg_left ew (by positivity))

end PredictiveMemory.Cubic.Schedule.Grid
