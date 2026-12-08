import PredictiveMemory.BExperimentCycle
import PredictiveMemory.BExperimentArray

/-! Finite fixed-clock signed arrays give actual admissible writes and common
reads in the Model control quotient. The value of every write is continuous in
the parameter even at switching times. The read may choose its sign discretely. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped NNReal Topology
namespace PredictiveMemory.CubicExperiment
open Replay

private def boundedDrive (W : ℝ → ℝ) (h : Measurable W) (duration : ℝ≥0) : Segment where
  duration := duration
  value t := max (-1) (min 1 (W t))
  measurable_value := measurable_const.max (measurable_const.min h)
  bounded_value t := abs_le.mpr ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩

private theorem singleton_dist (s r : Segment) (hr : r.duration = s.duration) (t : ℝ) :
    dist ((programRaw [s]).val t) ((programRaw [r]).val t) =
      if t < s.duration then |s.value t-r.value t| else 0 := by
  change ‖fun _ : Fin 1 => signal [s] t - signal [r] t‖ = _
  simp only [signal,hr]
  split_ifs <;> simp [Real.norm_eq_abs]

/-- Writes and reads occupy fixed windows and may include parking after the
last nonzero drive. All time profiles may be measurable, with jumps. -/
def boundedBank {d : ℕ} (W R : ℝ≥0) (write read : WriteSphere d → ℝ → ℝ)
    (hw : ∀ p, Measurable (write p)) (hr : ∀ p, Measurable (read p))
    (hc : ∀ t, Continuous (fun p => write p t)) : Bank d where
  writeTime := W
  readTime := R
  writes p := [boundedDrive (write p) (hw p) W]
  reads p := [boundedDrive (read p) (hr p) R]
  duration_write p := by simp [boundedDrive]
  duration_read p := by simp [boundedDrive]
  writes_l1 p := by
    let F (q : WriteSphere d) (t : ℝ) :=
      dist ((programRaw [boundedDrive (write p) (hw p) W]).val t)
        ((programRaw [boundedDrive (write q) (hw q) W]).val t)
    have hq (q : WriteSphere d) : Measurable (F q) :=
      (programRaw _).property.dist (programRaw _).property
    have hbound (q : WriteSphere d) (t : ℝ) : ‖F q t‖ ≤ 2 := by
      simp only [F,Real.norm_eq_abs,abs_of_nonneg dist_nonneg]
      rw [singleton_dist (boundedDrive (write p) (hw p) W) (boundedDrive (write q) (hw q) W) rfl]
      split_ifs
      · exact (abs_sub _ _).trans (by linarith [(boundedDrive (write p) (hw p) W).bounded_value t,
          (boundedDrive (write q) (hw q) W).bounded_value t])
      · norm_num
    have hcont (t : ℝ) : Continuous (fun q => F q t) := by
      have he (q) : F q t = if t < (W:ℝ) then
          |max (-1) (min 1 (write p t)) - max (-1) (min 1 (write q t))| else 0 :=
        singleton_dist (boundedDrive (write p) (hw p) W) (boundedDrive (write q) (hw q) W) rfl _
      simp_rw [he]
      split_ifs
      · fun_prop (disch := exact hc t)
      · exact continuous_const
    have hC : ContinuousAt (fun q => ∫ t in (0:ℝ)..W, F q t) p := by
      apply intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => (2 : ℝ))
      · exact .of_forall fun q => (hq q).aestronglyMeasurable
      · exact .of_forall fun q => .of_forall fun t _ => hbound q t
      · exact intervalIntegrable_const
      · exact .of_forall fun t _ => (hcont t).continuousAt
    simpa [F] using hC.tendsto

/-- Baseline plus a weighted sum of fixed pulse drives. Entries are means of
the polynomial sign on actual bins. The common read uses the sign of the same
entry, and requires no continuity in its choice. -/
def arrayDrive {M : ℕ} (base : ℝ → ℝ) (pulse : Fin M → ℝ → ℝ) (v : Fin M → ℝ) (t : ℝ) : ℝ :=
  base t + ∑ i, v i*pulse i t

theorem measurable_arrayDrive {M : ℕ} {base : ℝ → ℝ} (hb : Measurable base)
    {pulse : Fin M → ℝ → ℝ} (hp : ∀ i, Measurable (pulse i)) (v : Fin M → ℝ) :
    Measurable (arrayDrive base pulse v) := by
  unfold arrayDrive
  exact hb.add (Finset.measurable_sum _ fun i _ => measurable_const.mul (hp i))

def arrayBank {d M : ℕ} (W R : ℝ≥0) (wbase rbase : PreparedPath)
    (wpulse rpulse : Fin M → PreparedPath) : Bank d :=
  boundedBank W R
    (fun p => arrayDrive wbase.drive (fun i => (wpulse i).drive) (entries p))
    (fun p => arrayDrive rbase.drive (fun i => (rpulse i).drive) (fun i => Real.sign (entries p i)))
    (fun _ => measurable_arrayDrive wbase.drive_measurable (fun i => (wpulse i).drive_measurable) _)
    (fun _ => measurable_arrayDrive rbase.drive_measurable (fun i => (rpulse i).drive_measurable) _)
    (fun _ => continuous_const.add (continuous_finset_sum _ fun i _ =>
      ((continuous_apply i).comp continuous_entries).mul continuous_const))

end PredictiveMemory.CubicExperiment
