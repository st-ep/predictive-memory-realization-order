import PredictiveMemory.BUpperRealReadout
import PredictiveMemory.BUpperCellTrajectory
import PredictiveMemory.BUpperStoredTarget
import PredictiveMemory.BUpperSlotCyclesGain

/-! Close the feedback equation for the clocked predictor. The grid, lookup
tables, tracker gain and erase gain are all fixed before the input arrives. -/
noncomputable section
open Real Set Metric
open scoped NNReal
namespace PredictiveMemory.Cubic
open Schedule.Grid

theorem priced_window_recorders_proved : PricedWindowRecorders := by
  intro n q B D A Cdegree C L hn hq hB price bank rule mass P T a b lib feat
  let h := 8*L/(B:ℝ)^2
  let δ := exp (-L)/64
  let W := (A*L^2)^q
  have δp : 0 < δ := by dsimp [δ]; positivity
  have bp : 0 < (B:ℝ) := by exact_mod_cast price.block_pos
  have qp : 0 < q := by omega
  have W0 : 0 ≤ W := zero_le_one.trans price.weight
  obtain ⟨σ,σp,_,budget⟩ := choose_cell_accuracy n q (M:=2*(B:ℝ)^2) (h:=h) (δ:=δ) (W:=W)
    (by positivity) price.step_pos.le δp price.weight price.mass
  obtain ⟨S⟩ := choose_window_tables (B:=B) feat bank (h:=h) (W:=W) (σ:=σ) qp price.step_pos.le W0 σp mass
  obtain ⟨A₀⟩ := S.tune price.block_pos price.step_pos price.step_small δp
  let G := A₀.G
  let R := A₀.R
  let V := A₀.tracker
  let K := V.gain
  obtain ⟨F,F1,erase⟩ := G.choose_erase q D V.gain_pos.le A₀.R_one (le_max_left R V.bound) A₀.e_pos
  let bankRead := G.clockBank K F S
  let read := G.clockEstimate K F bankRead
  have readReg : LocallyLipschitz read := G.clockEstimate_regular K F bankRead (G.clockBank_regular K F S)
  let mom := fun y => momentTable feat.feature (lib.weights (read y))
  let summary := G.clockSummary K F lib feat.feature S.laws
  let init := momentTable feat.feature (lib.exactWeights restHistory)
  obtain ⟨phaseReg,gateReg,decayReg⟩ := G.clock_regular (q:=q) (D:=D) K F
  have hH : G.H=8*L := by
    change (B:ℝ)^2*G.h=8*L
    rw [A₀.h_eq]; dsimp only [h]; field_simp [bp.ne']
  have bankBudget : 2*(B:ℝ)^2*windowCellCharge n q h δ W σ σ + 160*sqrt n*exp (-G.H/4) ≤ δ/2 := by
    rw [hH]
    have restart : 160*sqrt n*exp (-(8*L)/4) ≤ δ/8 := price.restart
    exact (add_le_add budget restart).trans (by linarith only [δp])
  apply feedback_test_certificate lib feat.feature (zero_le_one.trans A₀.R_one) _ phaseReg _ _ gateReg decayReg
    read readReg summary (G.clockSummary_regular K F lib feat.feature S.laws) (initialRegisters init)
  intro u X
  dsimp only
  intro path
  have hx : G.RecorderPath K F R mom summary u (initialRegisters init) X := path
  let z := fun s : ℝ≥0 => read (G.clockPhase K F s,clipRegister R (X s))
  have hz : Continuous z := readReg.continuous.comp ((phaseReg.continuous.comp NNReal.continuous_coe).prodMk
    ((clipRegister_lipschitz R).continuous.comp (nonnegative_path_continuous path)))
  have hm (s d) : |mom (G.clockPhase K F s,clipRegister R (X s)) d| ≤ 1 := feat.weight_moment_bound _ d
  have reset := erase mom summary u init X hx feat.rest_moment_bound hm (fun s d =>
    (G.clockSummary_bound lib feat.feature S.laws V A₀.R_one S.summary.radius_pos.le _ _ d).trans (le_max_right ..))
  have source (s : ℝ) (hs : 0 ≤ s) : momentTable feat.feature (feedbackAtoms lib z s)=
      mom (G.clockPhase K F s,clipRegister R (X s)) := by simp only [feedbackAtoms,z,mom,Real.coe_toNNReal s hs]
  intro t early
  apply lt_of_le_of_lt (G.clockEstimate_error K F bankRead (clipRegister R (X t)) t.coe_nonneg (testVector P lib.query u t)
    (show 0 ≤ δ/2 by positivity) ?_) (show δ/2 < δ from half_lt_self δp)
  intro j pos i
  obtain ⟨k,ht,hage⟩ := G.positive_window (t:=t) pos
  let x := G.runningArguments R X j t
  let ys := fun g => G.groupPath K F R X j g (G.snapshotTime j k g t)
  have bounded (g) (l : Fin B) : ((ys g l).1:ℝ) ≤ h := by
    change (G.clockDuration K F j (cell g l) (G.clockPhase (q:=q) (D:=D) K F (G.snapshotTime j k g t)):ℝ) ≤ h
    rw [G.clockDuration_time]; exact (G.duration_le ..).trans_eq A₀.h_eq
  have storeAcc (g sign) := G.snapshot_summary lib feat.feature S.laws S.summary.radius_pos A₀.R_one
    (zero_le_one.trans F1) qp V A₀.taper_tracker hx hm (fun i s hs => (reset i s hs).trans A₀.summary)
    j k g sign ht (fun d => (S.groupSummary_bound W0 (ys g) (bounded g) sign d).trans A₀.R_cap)
  have cells := S.snapshot_cells A₀ rule mass qp δp.le σp W0 price.short V.gain_pos.le (zero_le_one.trans F1)
    hx reset z hz source j k t ht early
  have acc := S.bank_accuracy G δp.le σp.le j k t ht hage u restHistory (reached_rest P)
    x (fun _ => rfl) ys (G.snapshot_mix_actual S hx j k t ht) cells storeAcc (lib.query i)
  change |G.clockBank K F S j (G.clockPhase K F t,clipRegister R (X t)) i-test P (lib.query i) (currentHistory u t)| ≤ δ/2
  rw [G.clockBank_time,abs_sub_comm]
  exact acc.trans bankBudget

end PredictiveMemory.Cubic
