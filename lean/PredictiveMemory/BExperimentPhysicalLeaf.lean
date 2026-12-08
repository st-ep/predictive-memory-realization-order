import PredictiveMemory.BExperimentPhysicalSteps

/-! Four chronological integrations for a single leaf. All time integrals
are finite for measurable inputs and the nonnegative-time cut is valid at
startup. Integrating an error uses one mass of each physical kernel. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped NNReal BigOperators
namespace PredictiveMemory.CubicExperiment.PhaseGate
open BPhysical ScoreDesign Separated
variable {k S : ℕ}

theorem reg_pair (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (P : ReturnRows.Table) (E : Bool → Expansion (Fin (2*k+1))) (θ : ℝ) :
    Regular (quad (project (idealBoxPair D u l))) ∧
    Regular (quad (project (momentBoxPair D P E u))) ∧ Regular (quad (project (wiresBoxPair D P E θ u))) := by
  let a := fun z : Quad => max z.1 0
  let b := fun z : Quad => max z.2.1 0
  let c := fun z : Quad => max z.2.2.1 0
  let d := fun z : Quad => max z.2.2.2 0
  have ac : Continuous a := by dsimp [a]; fun_prop
  have bc : Continuous b := by dsimp [b]; fun_prop
  have cc : Continuous c := by dsimp [c]; fun_prop
  have dc : Continuous d := by dsimp [d]; fun_prop
  have scal : Regular (fun z => spanCoeff D P u (a z) (b z) (c z) (d z)) :=
    Regular.of_cont (((D.span_cont.comp (bc.sub ac)).mul (D.span_cont.comp (dc.sub cc))).mul
      (return_eval_cont P u ac bc cc dc (fun _ => le_max_right ..) (fun _ => le_max_right ..)
        (fun _ => le_max_right ..) (fun _ => le_max_right ..)))
  have mom (i : Bool) (x y : Quad → ℝ) (xc : Continuous x) (yc : Continuous y) : Regular (fun z => momentArm D.depth_pos (E i) u (x z) (y z)) :=
    (Regular.of_cont continuous_const).mul (Regular.sum (fun j => (Regular.of_cont continuous_const).mul
      ((reg_wires (Wires.ofRow D.depth_pos ((E i).field j)) u xc yc).1)))
  exact ⟨(reg_armBox D u l _ ac bc).mul (reg_armBox D u l _ cc dc),
    (scal.mul (mom false a b ac bc)).mul (mom true c d cc dc),
    (scal.mul (reg_armValue D.depth_pos _ u θ ac bc)).mul (reg_armValue D.depth_pos _ u θ cc dc)⟩

theorem leaf_ideal_value (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (t : ℝ≥0) :
    LeafError.value D.smoothing D.delay (idealBoxPair D u l) t = ∫ x in domain k t,D.integrand u l t x := by
  rw [D.ordered_leaf]
  unfold LeafError.value LeafError.read LeafError.delay LeafError.write idealBoxPair
  apply intervalIntegral.integral_congr; intro d _
  apply congrArg (fun z => D.smoothing ((t:ℝ)-d)*z)
  apply intervalIntegral.integral_congr; intro c _
  dsimp only
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro b _
  dsimp only
  rw [intervalIntegral.integral_mul_const]
  ring

theorem integrate_envelope (D : ScoreDesign k S) (F G : LeafError.BoxError) (t : ℝ≥0)
    (rf : Regular (quad (project F))) (rg : Regular (quad (project G))) (m : ℕ) {δ K H : ℝ} (hδ : 0 ≤ δ)
    (hK : ∀ s, 0 ≤ s → (∫ z in (0:ℝ)..s, |D.delay z|) ≤ K) (hH : ∀ s, 0 ≤ s → (∫ z in (0:ℝ)..s, |D.smoothing z|) ≤ H)
    (box : ∀ a b c d : ℝ, 0 ≤ a → a ≤ b → b ≤ c → c ≤ d → d ≤ t → |F a b c d-G a b c d| ≤
      δ*spanEnvelope m (b-a)*spanEnvelope m (d-c)) :
    |LeafError.value D.smoothing D.delay F t-LeafError.value D.smoothing D.delay G t| ≤ δ*(spanMass m)^2*K*H := by
  rw [←value_project D.smoothing D.delay F (show 0 ≤ (t:ℝ) from t.2),←value_project D.smoothing D.delay G (show 0 ≤ (t:ℝ) from t.2),←value_sub (show 0 ≤ (t:ℝ) from t.2)
    (reg_through rf D.smoothing_cont D.delay_cont t) (reg_through rg D.smoothing_cont D.delay_cont t)]
  apply LeafError.bound _ _ _ m hδ t.2 D.delay_cont D.smoothing_cont
    (reg_through (F:=fun a b c d => project F a b c d-project G a b c d) (rf.sub rg) D.smoothing_cont D.delay_cont t) hK hH
  intro a b c d ha hb hc hd ht
  simpa only [project,max_eq_left ha,max_eq_left (ha.trans hb),max_eq_left (ha.trans (hb.trans hc)),
    max_eq_left (ha.trans (hb.trans (hc.trans hd)))] using box a b c d ha hb hc hd ht

end PredictiveMemory.CubicExperiment.PhaseGate
