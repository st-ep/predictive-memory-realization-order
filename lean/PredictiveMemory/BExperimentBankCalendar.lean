import PredictiveMemory.BExperimentBankPaths
import PredictiveMemory.BExperimentBankPacking
import PredictiveMemory.BExperimentCycleMarkerBounds

/-! Place all prepared write and read cycles on one physical clock. Each
visited node receives only one marker patch even if many leaves share it.
Leaf writes use their polynomial bin means and both reads use the same sign. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped NNReal Topology
namespace PredictiveMemory.CubicExperiment
open Replay

namespace PreparedPath

private theorem ac_translate {f : ℝ → ℝ} (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b) (s a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun t => f (t-s)) a b := by
  have hint : IntervalIntegrable (fun t => deriv f (t-s)) volume a b := by
    simpa using (hf (a-s) (b-s)).intervalIntegrable_deriv.comp_sub_right s
  have eqn : (fun t => f (t-s)) = fun t => f (a-s)+∫ q in a..t, deriv f (q-s) := by
    funext t
    rw [intervalIntegral.integral_comp_sub_right,(hf (a-s) (t-s)).integral_deriv_eq_sub]
    ring
  rw [eqn]
  exact ((LipschitzWith.const (α:=ℝ) (f (a-s))).lipschitzOnWith.absolutelyContinuousOnInterval).fun_add
    (hint.absolutelyContinuousOnInterval_intervalIntegral (c:=a) (by simp))

/-- Translate a prepared segment without changing either of its physical
derivative relations or its measurable admissibility. -/
def shift (s : ℝ) (p : PreparedPath) : PreparedPath where
  displacement t := p.displacement (t-s)
  speed t := p.speed (t-s)
  acceleration t := p.acceleration (t-s)
  measurable_acceleration := p.measurable_acceleration.comp (measurable_id.sub measurable_const)
  displacement_ac := ac_translate p.displacement_ac s
  speed_ac := ac_translate p.speed_ac s
  displacement_deriv := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) (-s)).quasiMeasurePreserving.tendsto_ae p.displacement_deriv
    filter_upwards [h] with t ht
    change HasDerivAt p.displacement (p.speed (t+ -s)) (t+ -s) at ht
    simpa [sub_eq_add_neg] using ht.comp t ((hasDerivAt_id t).add_const (-s))
  speed_deriv := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) (-s)).quasiMeasurePreserving.tendsto_ae p.speed_deriv
    filter_upwards [h] with t ht
    change HasDerivAt p.speed (p.acceleration (t+ -s)) (t+ -s) at ht
    simpa [sub_eq_add_neg] using ht.comp t ((hasDerivAt_id t).add_const (-s))

theorem shift_drive (s : ℝ) (p : PreparedPath) (t : ℝ) : (shift s p).drive t = p.drive (t-s) := rfl

end PreparedPath
namespace Calendar
open PreparedPath

def crossing (lane m : ℝ) := 11/6+m/(2*lane)

/-- A fixed positive pass and its marker corrections. Their centers and
widths follow the selected layout and are independent of all payload values. -/
def pass (T lane : ℝ) {M : ℕ} (center width : Fin M → ℝ) : PreparedPath :=
  superpose (nominal lane) (fun i => markerPulse lane (crossing lane (center i)) (T*width i/lane)) (fun _ => 1)

def writesBase (J : ℕ) (P T lane : ℝ) {M : ℕ} (center width : Fin M → ℝ) : PreparedPath :=
  superpose (scale 0 (hinge 0)) (fun i : Fin J => shift (i.val*P) (pass T lane center width)) (fun _ => 1)

/-- Fixed-clock leaf pulse with two later compensations at 1.75 and 3.5
scaled widths. The entry itself is inserted by the bin array. -/
def payload {J S : ℕ} (P T lane w : ℝ) (leaf : Fin S → ℝ) (i : Fin (J*S)) : PreparedPath :=
  let slot : Fin J × Fin S := finProdFinEquiv.symm i
  let h := w/(2*lane)
  let d := (7/4:ℝ)*T*h
  shift (slot.1.val*P) (scale (1/10) (leafPulse (crossing lane (leaf slot.2)-h/2) h d))

/-- Periods fill the first J P units of each block. A write then parks to
age H; a read parks 2H after the last read period. -/
def bank {S M : ℕ} (J : ℕ) (P H : ℝ≥0) (T w : ℝ) (center width : Fin M → ℝ) (leaf : Fin S → ℝ) :
    Bank ((J*S)/4) :=
  arrayBank (M:=J*S) H (J*P+2*H) (writesBase J P T (4/100) center width) (writesBase J P T (5/100) center width)
    (payload (J:=J) P T (4/100) w leaf) (payload (J:=J) P T (5/100) w leaf)

/-- The final observation time does not depend on any selected array. -/
theorem bank_duration {S M : ℕ} (J : ℕ) (P H : ℝ≥0) (T w : ℝ) (center width : Fin M → ℝ) (leaf : Fin S → ℝ)
    (side : Bool) (ps : List (WriteSphere ((J*S)/4))) :
    duration ((bank J P H T w center width leaf).history side ps) = ps.length*(3*H+J*P) := by
  rw [Bank.duration_history]
  change (ps.length:ℝ≥0)*(H+(J*P+2*H))=_
  ring

/-- Distinct leaves using the same tree node at a fixed level generate
the very same marker. Removing duplicate pairs prevents duplicate forces. -/
def markerSet {k S : ℕ} (D : ScoreDesign k S) : Finset (ℕ × ℝ) := by
  classical
  exact Finset.univ.image (fun i : Fin S × Fin k => (i.2.val,D.marker i.1 i.2))

theorem marker_mem {k S : ℕ} (D : ScoreDesign k S) (l : Fin S) (j : Fin k) :
    (j.val,D.marker l j) ∈ markerSet D := by
  classical
  exact Finset.mem_image.mpr ⟨(l,j),Finset.mem_univ _,rfl⟩

/-- The fixed lower experiment for any packed design; the same complete bank
is used against every subsequently quantified online simulator. -/
def designBank {k S : ℕ} (D : ScoreDesign k S) (J : ℕ) (P H : ℝ≥0) (T : ℝ) : Bank ((J*S)/4) :=
  let E := Fintype.equivFin ↥(markerSet D)
  bank J P H T (D.width k) (fun i => (E.symm i).val.2)
    (fun i => D.width (E.symm i).val.1) (fun l => D.daughter l k)

end Calendar
end PredictiveMemory.CubicExperiment
