import PredictiveMemory.BUpperClockReadout
import PredictiveMemory.BUpperTrackingStrip
import PredictiveMemory.BUpperScheduleTapers

noncomputable section
open Real Filter Set Metric MeasureTheory
open scoped Topology NNReal
namespace PredictiveMemory.Cubic
open Schedule

/-- The radius, tracking gain and uniform source bound precede the gate
taper and all repeated windows. The constants are common to the two
signed moment vectors and all their coordinates. -/
structure SummaryTracker {B q D : ℕ} (Y : Bool → GroupArguments B q D → State D) (R V ν : ℝ) where
  width : ℝ
  gain : ℝ
  bound : ℝ
  width_pos : 0 < width
  gain_pos : 0 < gain
  bound_pos : 0 < bound
  bounded : ∀ v x, x ∈ closedBall (0 : GroupArguments B q D) R → ∀ d, |Y v x d|+ν/32 ≤ bound
  modulus : ∀ v x, x ∈ closedBall (0 : GroupArguments B q D) R →
    ∀ y, y ∈ closedBall (0 : GroupArguments B q D) R → dist x y ≤ V*(2*width) →
      ∀ d, |Y v x d-Y v y d| ≤ ν/64
  residual : exp (-(gain*width))*(2*bound) ≤ ν/32

theorem choose_summary_tracker {n B q D : ℕ} {P : Ensemble n 1} {δ : ℝ} {T₀ : ℝ≥0} {a b : Past 1 T₀}
    (lib : ChordLibrary P δ a b) (φ : Fin D → Fin lib.N → ℝ) (T : CellTables q lib.N D)
    (R V : ℝ) {ν : ℝ} (hp : 0 < ν) :
    Nonempty (SummaryTracker (fun s => CellTables.groupSummary lib φ T B s) R V ν) := by
  let X := GroupArguments B q D
  let S := closedBall (0:X) R
  let Y := fun (x : X) (s : Bool) => CellTables.groupSummary lib φ T B s x
  have yc : Continuous Y := continuous_pi fun s => (CellTables.groupSummary_regular lib φ T B s).continuous
  have compact : IsCompact S := isCompact_closedBall .. 
  obtain ⟨M,hM⟩ := compact.bddAbove_image yc.norm.continuousOn
  let m := |M|+ν+1
  have mp : 0 < m := by dsimp [m]; positivity
  obtain ⟨η,ep,mod⟩ := Metric.uniformContinuousOn_iff.mp (compact.uniformContinuousOn_of_continuous yc.continuousOn)
    (ν/64) (by positivity)
  let w := η/(4*(|V|+1))
  have wp : 0 < w := by dsimp [w]; positivity
  have wV : V*(2*w) < η := by
    have id := (div_mul_cancel₀ η (by positivity : 4*(|V|+1) ≠ 0))
    change w*(4*(|V|+1))=η at id
    have := mul_le_mul_of_nonneg_right (le_abs_self V) wp.le
    nlinarith only [id,this,wp,mul_nonneg (abs_nonneg V) wp.le]
  have limit := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_mul_const wp)))
  have near := (limit.mul_const (2*m)).eventually_le_const (show 0*(2*m) < ν/32 by rw [zero_mul]; positivity)
  obtain ⟨g,hg⟩ := eventually_atTop.mp near
  let K := max g 1
  refine ⟨⟨w,K,m,wp,zero_lt_one.trans_le (le_max_right ..),mp,?_,?_,hg K (le_max_left ..)⟩⟩
  · intro s x hx d
    have abs : |Y x s d| ≤ ‖Y x‖ := by
      rw [←Real.norm_eq_abs]
      exact (norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)
    have b := hM (mem_image_of_mem _ hx)
    change ‖Y x‖ ≤ M at b
    change |Y x s d|+ν/32 ≤ m
    dsimp only [m]; linarith only [abs,b,le_abs_self M,hp]
  · intro s x hx y hy hd d
    have e := mod x hx y hy (hd.trans_lt wV)
    exact (dist_le_pi_dist (Y x s) (Y y s) d).trans ((dist_le_pi_dist (Y x) (Y y) s).trans e.le)

theorem SummaryTracker.track {B q D : ℕ} {Y : Bool → GroupArguments B q D → State D} {R V ν : ℝ}
    (S : SummaryTracker Y R V ν) (hν : 0 < ν) (V0 : 0 ≤ V)
    {a b : ℝ} (ab : a ≤ b) (y : ℝ → GroupArguments B q D)
    (hy : ∀ t ∈ Icc a b,y t ∈ closedBall (0 : GroupArguments B q D) R)
    (speed : ∀ t ∈ Icc a b,∀ s ∈ Icc a b, dist (y t) (y s) ≤ V*|t-s|)
    (v : Bool) (d : Fin D) (reg : ContinuousOn (fun t => Y v (y t) d) (Icc a b))
    (χ x : ℝ → ℝ) (hc : Continuous χ) (nn : ∀ t ∈ Icc a b,0 ≤ χ t)
    (mass : ∀ t ∈ Icc a b, a+2*S.width ≤ t → S.width ≤ ∫ s in (t-2*S.width)..t,χ s)
    (eqn : ∀ c f, a ≤ c → c ≤ f → f ≤ b → Upper.OnCell x (fun t => (S.gain*χ t)*(Y v (y t) d-x t)) c f)
    (small : |x a-Y v (y a) d| ≤ ν/32) (t : ℝ) (ht : t ∈ Icc a b) : |x t-Y v (y t) d| ≤ ν/8 := by
  let f := fun t => Y v (y t) d
  have start := S.bounded v (y a) (hy a (left_mem_Icc.mpr ab)) d
  have init : |x a| ≤ S.bound := by
    have z := abs_sub_le (x a) (f a) 0
    simp only [sub_zero,f] at z; linarith only [z,small,start]
  have Z := tracking_strip ab S.width_pos S.gain_pos.le (by positivity : 0 ≤ ν/32) S.bound_pos.le
    (by positivity : 0 ≤ ν/64) χ f x hc nn reg (fun t h => by linarith only [S.bounded v (y t) (hy t h) d,hν])
    init small (fun t ht s hs gap => S.modulus v (y t) (hy t ht) (y s) (hy s hs)
      ((speed t ht s hs).trans (mul_le_mul_of_nonneg_left gap V0)) d) mass eqn t ht
  dsimp only [f] at Z; linarith only [Z,S.residual,hν]

end PredictiveMemory.Cubic
