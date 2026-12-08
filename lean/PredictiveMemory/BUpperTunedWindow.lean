import PredictiveMemory.BUpperScheduleSummary
import PredictiveMemory.BUpperTrackedGroup

/-! Choose every cell and transfer scale before any arriving input or
observation. The prestart width fixes the maximal detailed-register speed,
then the permanent tracker is selected, then the recording taper. -/
noncomputable section
open Real
open scoped NNReal
namespace PredictiveMemory.Cubic.WindowTables
variable {n q B D : ℕ} {P : Ensemble n 1} {δ h W σ : ℝ} {T : ℝ≥0} {a b : Past 1 T}
  {lib : ChordLibrary P δ a b} {feat : WindowFeatures lib D} {bank : PulseBank}
  (S : WindowTables (B:=B) (q:=q) feat bank h W σ)

structure TunedWindow where
  G : Schedule.Grid B
  h_eq : G.h=h
  R : ℝ
  R_one : 1 ≤ R
  R_cap : (B:ℝ)*cellVariation q h W ≤ R
  tracker : SummaryTracker (fun s => S.laws.groupSummary lib feat.feature B s) R
    (max 1 (Schedule.Grid.dataSpeed G.r R)) S.summary.radius
  taper_tracker : 2*G.w ≤ tracker.width
  e : ℝ
  e_pos : 0 < e
  start : e ≤ S.start.radius
  summary : e ≤ S.summary.radius/32
  word : e+2*G.w ≤ S.wordTolerance
  detail : (q:ℝ)*(e+2*G.w) ≤ S.detail.radius
  prestart_motion : 6400*sqrt n*(2*G.r) ≤ δ

theorem tune (hB : 0 < B) (hh : 0 < h) (hh1 : h ≤ 1) (hδ : 0 < δ) : Nonempty S.TunedWindow := by
  let R := max 1 ((B:ℝ)*cellVariation q h W)
  let V := 6400*sqrt n
  have v0 : 0 ≤ V := by dsimp [V]; positivity
  let r := min (h/8) (δ/(2*(V+1)))
  have rp : 0 < r := lt_min (by positivity) (by positivity)
  have rn : 8*r ≤ h := by linarith only [min_le_left (h/8) (δ/(2*(V+1)))]
  have rv := (le_div_iff₀ (show 0 < 2*(V+1) by positivity)).mp (show r ≤ δ/(2*(V+1)) from min_le_right ..)
  obtain ⟨A⟩ := choose_summary_tracker (B:=B) lib feat.feature S.laws R (max 1 (Schedule.Grid.dataSpeed r R)) S.summary.radius_pos
  let e := min (min S.start.radius (S.summary.radius/32)) (min (S.wordTolerance/2) (S.detail.radius/(2*((q:ℝ)+1))))
  have ep : 0 < e := lt_min (lt_min S.start.radius_pos (by linarith only [S.summary.radius_pos]))
    (lt_min (by linarith only [S.wordTolerance_pos]) (div_pos S.detail.radius_pos (by positivity)))
  have es : e ≤ S.start.radius := (min_le_left ..).trans (min_le_left ..)
  have em : e ≤ S.summary.radius/32 := (min_le_left ..).trans (min_le_right ..)
  have ew : e ≤ S.wordTolerance/2 := (min_le_right ..).trans (min_le_left ..)
  have ed : e ≤ S.detail.radius/(2*((q:ℝ)+1)) := (min_le_right ..).trans (min_le_right ..)
  let w := min (h/2) (min (A.width/2) (e/2))
  have wp : 0 < w := lt_min (by positivity) (lt_min (half_pos A.width_pos) (half_pos ep))
  have w₁ : w ≤ h/2 := min_le_left ..
  have w₂ : w ≤ A.width/2 := (min_le_right ..).trans (min_le_left ..)
  have w₃ : w ≤ e/2 := (min_le_right ..).trans (min_le_right ..)
  let G : Schedule.Grid B := ⟨h,w,r,hB,hh,hh1,wp,by linarith only [w₁],rp,rn⟩
  refine ⟨⟨G,rfl,R,le_max_left ..,le_max_right ..,A,?_,e,ep,es,em,?_,?_,?_⟩⟩
  · change 2*w ≤ A.width; linarith only [w₂]
  · change e+2*w ≤ S.wordTolerance; linarith only [ew,w₃]
  · change (q:ℝ)*(e+2*w) ≤ S.detail.radius
    have z := (le_div_iff₀ (show 0 < 2*((q:ℝ)+1) by positivity)).mp ed
    nlinarith only [z,ep,mul_le_mul_of_nonneg_left w₃ (Nat.cast_nonneg (α:=ℝ) q)]
  · change V*(2*r) ≤ δ
    linarith only [rv,rp]

end PredictiveMemory.Cubic.WindowTables
