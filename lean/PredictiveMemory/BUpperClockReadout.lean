import PredictiveMemory.BUpperClockSchedule
import PredictiveMemory.BUpperBankReadout

/-! The fixed laws for reading every cell in a group, tracking both
projected moment vectors, and blending the three current window outputs. -/
noncomputable section
open Real Filter Metric Finset
open scoped NNReal Topology
namespace PredictiveMemory.Cubic.Schedule.Grid
variable {q B D : ℕ} (G : Grid B) (K F : ℝ)

abbrev ClockRegisters (q B D : ℕ) := Clock q B D × State (registerCount q B D)

def arguments (j : Fin 3) (g : Fin (2*B)) (p : ClockRegisters q B D) : GroupArguments B q D :=
  groupArguments j g (fun i => G.clockDuration K F j i p.1,p.2)

theorem arguments_regular (j : Fin 3) (g : Fin (2*B)) : LocallyLipschitz (G.arguments (q:=q) (D:=D) K F j g) :=
  (groupArguments_regular j g).comp ((regular_array _ (fun i =>
    (G.clockDuration_regular K F j i).comp LipschitzWith.prod_fst.locallyLipschitz)).prodMk LipschitzWith.prod_snd.locallyLipschitz)

def clockSummary {n : ℕ} {P : Ensemble n 1} {δ : ℝ} {T₀ : ℝ≥0} {a b : Past 1 T₀} (lib : ChordLibrary P δ a b)
    (φ : Fin D → Fin lib.N → ℝ) (T : CellTables q lib.N D) (p : ClockRegisters q B D) (i : Fin (registerCount q B D)) : ℝ :=
  match registerAddress.symm i with
  | .inr (.inr ((j,g,sign),d)) => CellTables.groupSummary lib φ T B sign (G.arguments K F j g p) d
  | _ => 0

theorem clockSummary_regular {n : ℕ} {P : Ensemble n 1} {δ : ℝ} {T₀ : ℝ≥0} {a b : Past 1 T₀}
    (lib : ChordLibrary P δ a b) (φ : Fin D → Fin lib.N → ℝ) (T : CellTables q lib.N D) :
    LocallyLipschitz (G.clockSummary K F lib φ T) := by
  apply locallyLipschitz_fin; intro i
  unfold clockSummary; generalize registerAddress.symm i=z
  rcases z with x|x
  · exact LocallyLipschitz.const _
  rcases x with x|⟨⟨j,g,s⟩,d⟩
  · exact LocallyLipschitz.const _
  · exact (LipschitzWith.eval d).locallyLipschitz.comp ((CellTables.groupSummary_regular lib φ T B s).comp (G.arguments_regular K F j g))

theorem clockSummary_read {n : ℕ} {P : Ensemble n 1} {δ : ℝ} {T₀ : ℝ≥0} {a b : Past 1 T₀} (lib : ChordLibrary P δ a b)
    (φ : Fin D → Fin lib.N → ℝ) (T : CellTables q lib.N D) (p : ClockRegisters q B D) (j g s d) :
    G.clockSummary K F lib φ T p (registerAddress (.inr (.inr ((j,g,s),d)))) =
      CellTables.groupSummary lib φ T B s (G.arguments K F j g p) d := by simp [clockSummary]

def clockEstimate {J : ℕ} (bank : Fin 3 → ClockRegisters q B D → State J) (p : ClockRegisters q B D) : State J :=
  fun i => ∑ j:Fin 3,G.clockWeight K F j p.1*bank j p i

theorem clockEstimate_regular {J : ℕ} (bank : Fin 3 → ClockRegisters q B D → State J)
    (hr : ∀ j,LocallyLipschitz (bank j)) : LocallyLipschitz (G.clockEstimate K F bank) := by
  apply locallyLipschitz_fin; intro i
  have hc (j) : LocallyLipschitz (fun p : ClockRegisters q B D => G.clockWeight K F j p.1*bank j p i) :=
    (show ContDiff ℝ 1 (fun z : ℝ × ℝ => z.1*z.2) by fun_prop).locallyLipschitz.comp
      (((G.clockWeight_regular K F j).comp LipschitzWith.prod_fst.locallyLipschitz).prodMk ((LipschitzWith.eval i).locallyLipschitz.comp (hr j)))
  simpa only [clockEstimate,Fin.sum_univ_three] using ((hc 0).add (hc 1)).add (hc 2)

theorem clockEstimate_error {J : ℕ} (bank : Fin 3 → ClockRegisters q B D → State J) (z : State (registerCount q B D))
    {t : ℝ} (ht : 0 ≤ t) (trueValue : State J) {E : ℝ} (E0 : 0 ≤ E)
    (h : ∀ j,0 < Upper.rawBlend G.H j t → ∀ i, |bank j (G.clockPhase K F t,z) i-trueValue i| ≤ E) :
    dist (G.clockEstimate K F bank (G.clockPhase K F t,z)) trueValue ≤ E := by
  classical
  let w := fun j => Upper.rawBlend G.H j t
  have sum0 := Upper.blend_mass G.H_pos t
  apply (dist_pi_le_iff E0).mpr
  intro i; rw [Real.dist_eq]
  have eqn : G.clockEstimate K F bank (G.clockPhase K F t,z) i -trueValue i =
      (∑ j,w j*(bank j (G.clockPhase K F t,z) i-trueValue i))/(∑ j,w j) := by
    simp only [clockEstimate,G.clockWeight_time K F ht,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,w]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]; field_simp [sum0.ne']
  rw [eqn,abs_div,abs_of_pos sum0,div_le_iff₀ sum0]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [Finset.mul_sum]; apply Finset.sum_le_sum
  intro j _
  rw [abs_mul,abs_of_nonneg (Upper.rawBlend_nonneg ..),mul_comm E]
  rcases (Upper.rawBlend_nonneg G.H j t).eq_or_lt with e|p
  · simp [←e]
  · exact mul_le_mul_of_nonneg_left (h j p i) p.le

end PredictiveMemory.Cubic.Schedule.Grid
