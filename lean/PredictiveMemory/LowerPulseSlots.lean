import PredictiveMemory.InputMetric
import PredictiveMemory.Writes

/-! Fixed switch times for amplitude-controlled intervals and the encoder's
fixed-cut L¹ metric. The baseline outside the reserved slots may be any raw signal. -/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal
namespace PredictiveMemory.LowerPulse

structure Slot (j : ℕ) where
  start : ℝ
  stop : ℝ
  index : Fin j

abbrev Amplitudes (j : ℕ) (ρ : ℝ) := ↥(closedBall (0 : EuclideanSpace ℝ (Fin j)) ρ)

def slotControl {j : ℕ} {ρ : ℝ} (hρ : ρ ≤ 1) (b : Amplitudes j ρ) (i : Fin j) : Control 1 :=
  ⟨fun _ => b.val i, fun _ => by
    have h : ‖b.val‖ ≤ ρ := by simpa only [mem_closedBall, dist_zero_right] using b.property
    exact (show |b.val i| ≤ ‖b.val‖ from PiLp.norm_apply_le b.val i).trans (h.trans hρ)⟩

def slotsRaw {j : ℕ} {ρ : ℝ} (hρ : ρ ≤ 1) (base : RawInput 1)
    (b : Amplitudes j ρ) : List (Slot j) → RawInput 1
  | [] => base
  | s :: tail =>
    let rest := slotsRaw hρ base b tail
    ⟨(Ico s.start s.stop).piecewise (fun _ => slotControl hρ b s.index) rest.val,
      measurable_const.piecewise measurableSet_Ico rest.property⟩

theorem slotsRaw_dist {j : ℕ} {ρ : ℝ} (hρ : ρ ≤ 1) (base : RawInput 1)
    (b c : Amplitudes j ρ) (slots : List (Slot j)) (t : ℝ) :
    ‖((slotsRaw hρ base b slots).val t).val - ((slotsRaw hρ base c slots).val t).val‖ ≤ dist b c := by
  induction slots with
  | nil => simp [slotsRaw]
  | cons s tail ih =>
    by_cases h : t ∈ Ico s.start s.stop
    · simp only [slotsRaw, Set.piecewise, h, if_true]
      apply (pi_norm_le_iff_of_nonneg dist_nonneg).2
      intro i
      exact PiLp.dist_apply_le b.val c.val s.index
    · simpa only [slotsRaw, Set.piecewise,h,if_false] using ih

/-- The L¹ distance of raw histories is controlled by a uniform bound on their difference. -/
theorem pastDist_le_of_bound {m : ℕ} (T : ℝ≥0) (u v : RawInput m) (C : ℝ)
    (h : ∀ t ∈ Icc (0:ℝ) T, ‖(u.val t).val - (v.val t).val‖ ≤ C) :
    pastDist (pastOf T u) (pastOf T v) ≤ T*C := by
  have hu : (pastRep (pastOf T u)).val =ᵐ[volume.restrict (Icc (0:ℝ) T)] u.val :=
    Quotient.mk_out (s:=inputSetoid m _) _
  have hv : (pastRep (pastOf T v)).val =ᵐ[volume.restrict (Icc (0:ℝ) T)] v.val :=
    Quotient.mk_out (s:=inputSetoid m _) _
  calc
    _ ≤ ∫ _t in Icc (0:ℝ) T, C := by
      apply integral_mono_ae (pastDist_integrable _ _) (integrableOn_const (hs:=isCompact_Icc.measure_lt_top.ne))
      filter_upwards [hu,hv,ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=T))] with t h₁ h₂ ht
      simpa only [h₁,h₂] using h t ht
    _ = T*C := by rw [setIntegral_const,Real.volume_real_Icc_of_le (a:=0) (b:=(T:ℝ)) T.2,sub_zero,smul_eq_mul]

theorem slotsPast_dist {j : ℕ} {ρ : ℝ} (hρ : ρ ≤ 1) (base : RawInput 1)
    (b c : Amplitudes j ρ) (slots : List (Slot j)) (T : ℝ≥0) :
    pastDist (pastOf T (slotsRaw hρ base b slots)) (pastOf T (slotsRaw hρ base c slots)) ≤ T*dist b c :=
  pastDist_le_of_bound T _ _ _ fun t _ => slotsRaw_dist hρ base b c slots t

theorem slotsPast_continuous {j N : ℕ} {ρ : ℝ} (hρ : ρ ≤ 1) (base : RawInput 1)
    (slots : List (Slot j)) (T : ℝ≥0) (b : Replay.WriteSphere N → Amplitudes j ρ)
    (hb : Continuous b) (p : Replay.WriteSphere N) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q, dist q p < δ →
      pastDist (pastOf T (slotsRaw hρ base (b p) slots)) (pastOf T (slotsRaw hρ base (b q) slots)) < η := by
  have hpos : 0 < (T:ℝ)+1 := by positivity
  obtain ⟨δ,hδ,h⟩ := Metric.continuous_iff.mp hb p (η/((T:ℝ)+1)) (div_pos hη hpos)
  refine ⟨δ,hδ,fun q hq => (slotsPast_dist hρ base _ _ slots T).trans_lt ?_⟩
  have hh := (lt_div_iff₀ hpos).mp (h q hq)
  rw [dist_comm (b q) (b p)] at hh
  nlinarith [dist_nonneg (x:=b p) (y:=b q)]
end PredictiveMemory.LowerPulse
