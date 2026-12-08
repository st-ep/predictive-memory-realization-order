import PredictiveMemory.BExperimentBankDrives
import PredictiveMemory.BExperimentCycleMarks

/-! The actual arrays executed in a bank are superpositions of finitely many
prescribed displacement paths. Disjoint supports give a bound independent of
the number of bins and leave a uniform margin inside the input cube. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped NNReal Topology
namespace PredictiveMemory.CubicExperiment
open Replay
namespace PreparedPath

private theorem sum_ac {M : ℕ} (f : Fin M → ℝ → ℝ) {a b : ℝ}
    (h : ∀ i, AbsolutelyContinuousOnInterval (f i) a b) (s : Finset (Fin M)) :
    AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ s, f i t) a b := by
  induction s using Finset.induction_on with
  | empty => simpa using (LipschitzWith.const (α:=ℝ) (0:ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval (a:=a) (b:=b)
  | @insert i s hi ih => simpa [Finset.sum_insert hi] using (h i).fun_add ih

private theorem sum_der {M : ℕ} {f g : Fin M → ℝ → ℝ}
    (h : ∀ i, ∀ᵐ t, HasDerivAt (f i) (g i t) t) :
    ∀ᵐ t, HasDerivAt (fun s => ∑ i, f i s) (∑ i, g i t) t := by
  filter_upwards [ae_all_iff.mpr h] with t ht
  exact HasDerivAt.fun_sum (u:=Finset.univ) fun i _ => ht i

/-- One prepared physical trajectory for the whole array. -/
def superpose {M : ℕ} (base : PreparedPath) (pulse : Fin M → PreparedPath) (v : Fin M → ℝ) : PreparedPath where
  displacement t := arrayDrive base.displacement (fun i => (pulse i).displacement) v t
  speed t := arrayDrive base.speed (fun i => (pulse i).speed) v t
  acceleration t := arrayDrive base.acceleration (fun i => (pulse i).acceleration) v t
  measurable_acceleration := measurable_arrayDrive base.measurable_acceleration (fun i => (pulse i).measurable_acceleration) _
  displacement_ac a b := (base.displacement_ac a b).fun_add (sum_ac _ (fun i => ((pulse i).displacement_ac a b).const_mul (v i)) _)
  speed_ac a b := (base.speed_ac a b).fun_add (sum_ac _ (fun i => ((pulse i).speed_ac a b).const_mul (v i)) _)
  displacement_deriv := by
    filter_upwards [base.displacement_deriv,
      sum_der (fun i => (pulse i).displacement_deriv.mono fun _ d => d.const_mul (v i))] with t hb hp
    exact hb.add hp
  speed_deriv := by
    filter_upwards [base.speed_deriv,
      sum_der (fun i => (pulse i).speed_deriv.mono fun _ d => d.const_mul (v i))] with t hb hp
    exact hb.add hp

@[simp] theorem drive_superpose {M : ℕ} (base : PreparedPath) (pulse : Fin M → PreparedPath) (v : Fin M → ℝ) :
    (superpose base pulse v).drive = arrayDrive base.drive (fun i => (pulse i).drive) v := by
  funext t
  simp only [drive,superpose,arrayDrive,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  ring_nf

/-- Positive input margin from disjoint perturbations. The pulse count does
not enter the estimate, since at a fixed time at most one pulse can act. -/
theorem superpose_bound {M : ℕ} (base : PreparedPath) (pulse : Fin M → PreparedPath) (v : Fin M → ℝ)
    (t : ℝ) (hv : ∀ i, |v i| ≤ 1) (hb : |base.drive t| ≤ 11/15)
    (hp : ∀ i, |(pulse i).drive t| ≤ 1/4) (hd : ∀ i j, (pulse i).drive t ≠ 0 → (pulse j).drive t ≠ 0 → i=j) :
    |(superpose base pulse v).drive t| ≤ 59/60 := by
  rw [drive_superpose,arrayDrive]
  by_cases h : ∃ i, (pulse i).drive t ≠ 0
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single i (fun j _ hji => by
      have hzero : (pulse j).drive t = 0 := not_ne_iff.mp (fun hj => hji (hd j i hj hi))
      rw [hzero,mul_zero]) (by simp)]
    exact (abs_add_le ..).trans (by rw [abs_mul]; nlinarith [mul_le_mul (hv i) (hp i) (abs_nonneg _) zero_le_one])
  · push_neg at h
    simp only [h,mul_zero,Finset.sum_const_zero,add_zero]
    linarith

end PreparedPath

private theorem segment_ext {a b : Segment} (h : a.duration=b.duration) (hv : ∀ t, a.value t=b.value t) : a=b := by
  cases a; cases b
  simp only [Segment.mk.injEq] at *
  exact ⟨h,funext hv⟩

/-- The genuine program chosen after any previous collision has the actual
prepared path for its signed bin array. -/
theorem arrayBank_write {d M : ℕ} (W R : ℝ≥0) (wb rb : PreparedPath) (wp rp : Fin M → PreparedPath)
    (p : WriteSphere d) :
    (arrayBank W R wb rb wp rp).writes p = [(PreparedPath.superpose wb wp (entries p)).segment W] := by
  apply congrArg (fun x : Segment => [x])
  apply segment_ext
  · rfl
  intro t
  change max (-1) (min 1 _) = max (-1) (min 1 ((PreparedPath.superpose wb wp (entries p)).drive t))
  rw [PreparedPath.drive_superpose]

theorem arrayBank_read {d M : ℕ} (W R : ℝ≥0) (wb rb : PreparedPath) (wp rp : Fin M → PreparedPath)
    (p : WriteSphere d) :
    (arrayBank W R wb rb wp rp).reads p =
      [(PreparedPath.superpose rb rp (fun i => sign (entries p i))).segment R] := by
  apply congrArg (fun x : Segment => [x])
  apply segment_ext
  · rfl
  intro t
  change max (-1) (min 1 _) = max (-1) (min 1 ((PreparedPath.superpose rb rp (fun i => sign (entries p i))).drive t))
  rw [PreparedPath.drive_superpose]

end PredictiveMemory.CubicExperiment
