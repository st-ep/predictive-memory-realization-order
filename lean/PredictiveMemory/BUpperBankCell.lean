import PredictiveMemory.BUpperWindowTables
import PredictiveMemory.BUpperCellShift

/-! Local correctness of the particular cell lookup in the running bank.
The raw arguments are its real coarse word rows, prestart moments, and
detailed moment rows. A single finite physical row works for every future. -/
noncomputable section
open Set Finset MeasureTheory Metric Real
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

def cellVariation (q : ℕ) (h W : ℝ) := (3:ℝ)^q*((h^q+h^q)*W)
def correctionCharge (n q : ℕ) (h δ W σ : ℝ) :=
  (∑ k ∈ range q, (3:ℝ)^k*((δ+20*W)*σ)) +
    3^q*(h^q*((δ+W*(12*δ))+(δ+W*(12*δ+(2*δ+σ)))+W*(2*δ))+W*σ) +
    3^q*(h^q*(W*(6400*sqrt n)*h*σ))

theorem correctionCharge_eq (n q : ℕ) (h δ W σ : ℝ) :
    correctionCharge n q h δ W σ + 12*δ*cellVariation q h W + 3*σ = windowCellCharge n q h δ W σ σ := rfl

theorem prefixBlock_full (prog : RawInput 1) (d : unitInterval) :
    prefixBlock prog d 1 = ⟨durationNN d,coarseInput prog d.val⟩ := by
  unfold prefixBlock durationNN
  congr 2
  simp

theorem cellState_end (P : Ensemble n 1) (x : JointCube P) (u : Input 1) (d : ℝ≥0) (i : Fin P.population) :
    cellState P x u d d i = Upper.advance (P.unit i) ⟨d,u⟩ (x i) := by
  apply Subtype.ext
  simp [cellState,Upper.advance]

namespace WindowTables
variable {n q B D : ℕ} {P : Ensemble n 1} {δ : ℝ} {T : ℝ≥0} {a b : Past 1 T}
  {lib : ChordLibrary P δ a b} {feat : WindowFeatures lib D} {bank : PulseBank} {h W σ : ℝ}

def cellMix (S : WindowTables (B:=B) (q:=q) feat bank h W σ) (i : Fin B) (y : GroupArguments B q D) : CoarseMixture :=
  (S.laws.programLaw i).eval y

def cellCorrection (S : WindowTables (B:=B) (q:=q) feat bank h W σ) (i : Fin B) (y : GroupArguments B q D) : HistoryRow :=
  LawRow.eval (S.laws.correction P i) y

theorem cell_accuracy (S : WindowTables (B:=B) (q:=q) feat bank h W σ)
    (rule : PhysicalWordRule n q bank δ) (mass : ∀ w : List (Fin 2), w.length ≤ q → bank.mass w ≤ W)
    (hq : 0 < q) (hδ : 0 ≤ δ) (hσ : 0 < σ) (hW : 0 ≤ W)
    (i : Fin B) (y : GroupArguments B q D) (c : History 1) (u : Input 1)
    (d : ℝ≥0) (hd : d=durationNN (y i).1) (hdt : (d:ℝ) ≤ h) (hshort : 40*(d:ℝ) ≤ pulseRange n/8)
    (μ : ℝ → State lib.N) (hμ : ∀ j s t, IntervalIntegrable (fun r => μ r j) volume s t)
    (hp : ∀ s ∈ Icc (0:ℝ) d, (∀ j, 0 ≤ μ s j) ∧ ∑ j, μ s j=1)
    (hnear : ∀ s ∈ Ico (0:ℝ) d, ∀ j, 0 < μ s j → ∀ ξ,
      |jointTest P (cellState P (jointReached P c) u d s) ξ - test P ξ (lib.history j)| ≤ 12*δ)
    (π₀ : State lib.N) (hn₀ : ∀ i, 0 ≤ π₀ i) (hs₀ : ∑ i,π₀ i=1)
    (hstart : ∀ j, 0 < π₀ j → ∀ ξ, |test P ξ c-test P ξ (lib.history j)| ≤ 12*δ)
    (hstartRec : dist (y i).2.2.1 (momentTable feat.feature π₀) ≤ S.start.radius)
    (hwordRec : ∀ w : List (Fin 3), ∀ hw : w.length=q,
      dist ((y i).2.2.2 (encodeWord w hw.le)) (momentTable feat.feature (integratedAtoms (inputRep u) μ 0 w d)) ≤ S.detail.radius)
    (hcoarse : ∀ k, 0 < S.coarse.weight ((d:ℝ),(y i).2.1) k → ∀ w : List (Fin 3), w.length<q →
      |wordMoment (inputRep u) (fun _ => 1) 0 w d -
        wordMoment (inputRep (coarseInput (S.coarse.program k) d)) (fun _ => 1) 0 w d| ≤ σ) :
    HistoryRow.variation (S.cellCorrection i y) ≤ cellVariation q h W ∧ ∀ τ : Observation 1,
      |test P τ (appendBlock c ⟨d,u⟩) -
        (HistoryRow.read (HistoryRow.push (S.cellMix i y) [(1,c)]) (test P τ) + HistoryRow.read (S.cellCorrection i y) (test P τ))| ≤
        correctionCharge n q h δ W σ := by
  let p₀ := S.laws.start i y
  let p := fun w => S.laws.detail i w y
  let z := fun j => jointReached P (lib.history j)
  let x := jointReached P c
  let wgt := S.coarse.weight ((d:ℝ),(y i).2.1)
  let prog := S.coarse.program
  let row := fun k => HistoryRow.cellRow bank lib.history p p₀ (prog k) d S.tick (S.quad k) q
  have hdir : (d:ℝ) = (y i).1.val := congrArg NNReal.toReal hd
  have hgate := durationWeight_bounds (σ/40) (d:ℝ)
  have hx (w : List (Fin 3)) (hw : w.length ≤ q) : p w = durationWeight (σ/40) d • S.detail.law ((y i).2.2.2 (encodeWord w hw)) := by
    simp only [p,CellTables.detail,dif_pos hw,hdir,WindowTables.laws]
  have hpn (w : List (Fin 3)) (j) : 0 ≤ p w j := by
    by_cases hw : w.length ≤ q
    · rw [hx w hw]
      exact mul_nonneg hgate.1 ((S.detail.bounded _).1 j)
    · simp [p,CellTables.detail,hw]
  have hps (w : List (Fin 3)) (hw : w.length=q) : ∑ j,p w j ≤ h^q := by
    rw [hx w hw.le]
    simp only [Pi.smul_apply,smul_eq_mul,←Finset.mul_sum]
    exact (mul_le_of_le_one_left (Finset.sum_nonneg (fun j _ => (S.detail.bounded _).1 j)) hgate.2).trans (S.detail.bounded _).2
  have hrows k := S.rows k d p p₀ hpn (S.start.bounded _).1 hps (S.start.bounded _).2
  have hrow : S.cellCorrection i y = HistoryRow.combine wgt row := by
    unfold cellCorrection
    rw [CellTables.eval_correction]
    subst d
    rfl
  have hsum : ∑ k,wgt k=1 := S.coarse.sum _
  have hwt k : 0 ≤ wgt k := S.coarse.nonneg _ _
  have bid : ∀ {s : ℕ} (p : Fin s → ℝ) (f : Fin s → ℝ) {E : ℝ}, (∀ j, 0 ≤ p j) → (∑ j,p j=1) →
      (∀ j, 0 < p j → f j ≤ E) → ∑ j,p j*f j ≤ E := by
    intro s p f E hp hs h
    calc
      _ ≤ ∑ j,p j*E := Finset.sum_le_sum fun j _ => by
        rcases (hp j).eq_or_lt with e|e
        · simp [←e]
        · exact mul_le_mul_of_nonneg_left (h j e) (hp j)
      _ = _ := by rw [←Finset.sum_mul,hs,one_mul]
  have hpq := pow_le_pow_left₀ d.coe_nonneg hdt q
  constructor
  · rw [hrow,HistoryRow.variation_combine]
    simp only [abs_of_nonneg (hwt _)]
    apply bid wgt _ hwt hsum
    intro k _
    exact (hrows k).1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_le_add (le_refl _) hpq) hW) (by positivity))
  · intro τ
    let trueVal := test P τ (appendBlock c ⟨d,u⟩)
    let coarseVal (k) := test P τ (appendBlock c ⟨d,coarseInput (prog k) d⟩)
    have hterm (v : Input 1) : jointTest P (cellState P x v d d) τ = test P τ (appendBlock c ⟨d,v⟩) := by
      rw [←jointTest_reached]
      congr 1
      exact funext (fun i => (cellState_end P x v d i).trans (jointReached_append P c ⟨d,v⟩ i).symm)
    have hdec ξ : |atomRead π₀ (fun j => jointTest P (z j) ξ) - atomRead p₀ (fun j => jointTest P (z j) ξ)| ≤ 2*δ+σ := by
      have hh := S.start.accurate ⟨π₀,hn₀,hs₀.le⟩ _ hstartRec ξ
      simp only [z,jointTest_reached]
      change |atomRead π₀ _ - atomRead (S.start.law _) _| ≤ _
      change |atomRead π₀ _ - atomRead (S.start.law _) _| ≤ 2*δ*(∑ j,π₀ j)+σ/2 at hh
      rw [hs₀,mul_one] at hh
      exact hh.trans (by linarith only [hσ])
    have hdet (w : List (Fin 3)) (hw : w.length=q) (ξ) :
        |atomRead (integratedAtoms (inputRep u) μ 0 w d) (fun j => jointTest P (z j) ξ) - atomRead (p w) (fun j => jointTest P (z j) ξ)| ≤
          2*δ*(∑ j, integratedAtoms (inputRep u) μ 0 w d j)+σ := by
      let v := integratedAtoms (inputRep u) μ 0 w d
      have hn : ∀ j, 0 ≤ v j := integratedAtoms_nonneg (inputRep u) μ (a:=0) (h:=(d:ℝ)) (fun t ht => (hp t (by simpa using ht)).1) w d (by simp)
      have hm := integratedAtoms_mass (inputRep u) μ hμ d.coe_nonneg (a:=0) (fun t ht => (hp t (by simpa using ht)).2) w d (by simp)
      rw [hw] at hm
      have hh := S.detail.accurate ⟨v,hn,hm.trans hpq⟩ _ (hwordRec w hw) ξ
      rw [hx w hw.le]
      simp only [z,jointTest_reached]
      have H := gated_detail_accuracy v _ _ (d:=(d:ℝ)) (q:=q) ⟨d.coe_nonneg,hdir ▸ (y i).1.2.2⟩ (by positivity : 0 < σ/40)
        (by norm_num : 0 ≤ (20:ℝ)) hδ (half_pos hσ).le hq hn hm (fun j => abs_test_le P ξ (lib.history j)) hh
      exact H.trans_eq (by ring)
    have hC (k) (hk : 0 < wgt k) : |trueVal - (coarseVal k + HistoryRow.read (row k) (test P τ))| ≤ correctionCharge n q h δ W σ := by
      let v := coarseInput (prog k) d
      have e := corrected_cell rule hδ (show 0 ≤ 12*δ by positivity) (show 0 ≤ 2*δ+σ by positivity) hσ.le hq mass
        P x u v d hshort τ z μ hμ hp (by simpa only [z,jointTest_reached] using hnear)
        π₀ p₀ hn₀ hs₀ (by simpa only [x,z,jointTest_reached] using hstart) hdec p hdet (hcoarse k hk)
      rw [hterm,hterm] at e
      have f := (hrows k).2 τ
      let middle := branchSum (fun w => trueWordCorrection bank P z p τ w - coarseWordCorrection bank P z p₀ v d τ w) q []
      have ee := abs_sub_le (trueVal-coarseVal k) middle (HistoryRow.read (row k) (test P τ))
      have hE := ee.trans (add_le_add e f)
      change |trueVal-(coarseVal k+_)| ≤ _
      rw [←sub_sub]
      apply hE.trans
      unfold correctionCharge
      have hh := d.coe_nonneg.trans hdt
      gcongr <;> positivity
    have el : HistoryRow.read (HistoryRow.push (S.cellMix i y) [(1,c)]) (test P τ) = ∑ k,wgt k * coarseVal k := by
      rw [HistoryRow.read_push]
      simp only [HistoryRow.read,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,one_mul,add_zero,←test_append]
      subst d
      simp [cellMix,ProgramLaw.eval,CellTables.programLaw,WindowTables.laws,wgt,coarseVal,prog,prefixBlock_full]
      rfl
    rw [el,hrow,HistoryRow.read_combine]
    change |trueVal-_| ≤ _
    have et : trueVal = ∑ k,wgt k*trueVal := by rw [←Finset.sum_mul,hsum,one_mul]
    nth_rw 1 [et]
    rw [←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    simp only [←mul_add,←mul_sub,abs_mul,abs_of_nonneg (hwt _)]
    exact bid wgt _ hwt hsum hC

end WindowTables
end PredictiveMemory.Cubic
