import PredictiveMemory.LowerPulsePath
import PredictiveMemory.LowerPulseMixed

/-! Composition of complex-time polynomial pulses and analytic recovery of mixed
time derivatives on polydiscs whose radius decays inversely with word length. -/

noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology NNReal
namespace PredictiveMemory.LowerPulse

def terminal (n : ℕ) : PathState n →L[ℂ] (Fin n → ℂ) := ContinuousLinearMap.pi
  fun i => (ContinuousMap.evalCLM ℂ (⟨1,by simp⟩ : PulseTime)).comp (ContinuousLinearMap.proj i)

theorem terminal_norm {n : ℕ} (y : PathState n) : ‖terminal n y‖ ≤ ‖y‖ :=
  norm_pathValue _ _

structure PulseChart {n : ℕ} (Q : Fin n → MvPolynomial (Fin n) ℝ) (R δ M : ℝ) where
  path : (ℂ × (Fin n → ℂ)) → PathState n
  analytic : AnalyticOnNhd ℂ path (ball 0 δ ×ˢ ball 0 (R/2))
  integral : ∀ z x, ‖z‖ < δ → ‖x‖ < R/2 → ∀ i (t : PulseTime),
    path (z,x) i t = x i + z * ∫ s in (0:ℝ)..t.val, fieldValue Q (pathValue (path (z,x)) (timeClip s)) i
  displacement : ∀ z x, ‖z‖ < δ → ‖x‖ < R/2 → ‖path (z,x) - constantPath n x‖ ≤ ‖z‖*M

def polynomialChart {n : ℕ} (Q : Fin n → MvPolynomial (Fin n) ℝ) {R δ M : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hM : 0 ≤ M) {K : ℝ≥0}
    (hsize : δ*M ≤ R/2) (hsmall : δ*K ≤ 1/2)
    (hb : ∀ x, ‖x‖ ≤ R → ‖fieldValue Q x‖ ≤ M)
    (hlip : LipschitzOnWith K (fieldValue Q) (closedBall 0 R)) : PulseChart Q R δ M := by
  let h := analytic_polynomial_pulse Q hR hδ hM hsize hsmall hb hlip
  exact ⟨h.choose,h.choose_spec.1,fun z x hz hx => (h.choose_spec.2 z x hz hx).2.2,
    fun z x hz hx => (h.choose_spec.2 z x hz hx).2.1⟩

namespace PulseChart
variable {n : ℕ} {Q : Fin n → MvPolynomial (Fin n) ℝ} {R δ M : ℝ} (c : PulseChart Q R δ M)

def flow (p : ℂ × (Fin n → ℂ)) : Fin n → ℂ := terminal n (c.path p)

theorem flow_analytic {p : ℂ × (Fin n → ℂ)} (hz : ‖p.1‖ < δ) (hx : ‖p.2‖ < R/2) :
    AnalyticAt ℂ c.flow p := (terminal n).analyticAt _ |>.comp (c.analytic _ ⟨mem_ball_zero_iff.mpr hz,mem_ball_zero_iff.mpr hx⟩)

theorem flow_displacement {z : ℂ} {x : Fin n → ℂ} (hz : ‖z‖ < δ) (hx : ‖x‖ < R/2) :
    ‖c.flow (z,x) - x‖ ≤ ‖z‖*M :=
  (terminal_norm (c.path (z,x) - constantPath n x)).trans (c.displacement z x hz hx)

theorem path_zero {x : Fin n → ℂ} (hδ : 0 < δ) (hx : ‖x‖ < R/2) :
    c.path (0,x) = constantPath n x := by
  ext i t
  simpa using c.integral 0 x (by simpa using hδ) hx i t

theorem flow_zero {x : Fin n → ℂ} (hδ : 0 < δ) (hx : ‖x‖ < R/2) : c.flow (0,x) = x := by
  rw [flow,c.path_zero hδ hx]
  rfl

/-- The time derivative at zero is exactly the original polynomial field. -/
theorem flow_deriv_zero {x : Fin n → ℂ} (hδ : 0 < δ) (hx : ‖x‖ < R/2) :
    HasDerivAt (fun z : ℂ => c.flow (z,x)) (fieldValue Q x) 0 := by
  let B := fun z : ℂ => terminal n (integratePath n (pathField Q (c.path (z,x))))
  have hpath : AnalyticAt ℂ (fun z : ℂ => c.path (z,x)) 0 :=
    (c.analytic _ ⟨mem_ball_self hδ,mem_ball_zero_iff.mpr hx⟩).comp (analyticAt_id.prod analyticAt_const)
  have hB : AnalyticAt ℂ B 0 := (terminal n).analyticAt _ |>.comp
    (((integratePath n).analyticAt _).comp ((pathField_analytic _ _).comp hpath))
  have he : (fun z : ℂ => c.flow (z,x)) =ᶠ[𝓝 0] (fun z : ℂ => x + z • B z) := by
    filter_upwards [ball_mem_nhds (0:ℂ) hδ] with z hz
    ext i
    have h := c.integral z x (mem_ball_zero_iff.mp hz) hx i ⟨1,by simp⟩
    change c.flow (z,x) i = x i + z * ∫ s in (0:ℝ)..1, pathField Q (c.path (z,x)) i (timeClip s)
    simpa only [pathField_apply] using h
  have hb0 : B 0 = fieldValue Q x := by
    ext i
    change (∫ s in (0:ℝ)..1, pathField Q (c.path (0,x)) i (timeClip s)) = fieldValue Q x i
    rw [c.path_zero hδ hx]
    simp only [pathField_apply,show ∀ t : PulseTime, pathValue (constantPath n x) t = x from fun _ => rfl]
    simp
  have h := ((hasDerivAt_id (0:ℂ)).smul hB.differentiableAt.hasDerivAt).const_add x
  exact (by simpa only [id_eq,zero_smul,one_smul,add_zero,zero_add,hb0] using h :
    HasDerivAt (fun z : ℂ => x + z • B z) (fieldValue Q x) 0).congr_of_eventuallyEq he
end PulseChart

/-- Programs are listed in reverse chronological order so that appending one
last pulse is a single constructor. The time coordinates remain individually labeled. -/
def complexProgram {n q : ℕ} (step : Fin q → (ℂ × (Fin n → ℂ)) → (Fin n → ℂ))
    (x : Fin n → ℂ) (z : Fin q → ℂ) : List (Fin q) → (Fin n → ℂ)
  | [] => x
  | i :: before => step i (z i, complexProgram step x z before)

theorem program_analytic_bound {n q : ℕ} {Q : Fin q → Fin n → MvPolynomial (Fin n) ℝ}
    {R δ M ρ : ℝ} (charts : ∀ j, PulseChart (Q j) R δ M) (hM : 0 ≤ M)
    (hρ : 0 < ρ) (hδ : ρ ≤ δ) (x : Fin n → ℂ) (I : List (Fin q))
    (hsize : ‖x‖ + I.length * (ρ*M) < R/2) :
    let run := fun z => complexProgram (fun j => (charts j).flow) x z I
    AnalyticOnNhd ℂ run (ball 0 ρ) ∧ ∀ z ∈ ball (0 : Fin q → ℂ) ρ,
      ‖run z‖ ≤ ‖x‖ + I.length * (ρ*M) := by
  induction I with
  | nil => exact ⟨fun _ _ => analyticAt_const,fun _ _ => by simp [complexProgram]⟩
  | cons i I ih =>
    have hprev : ‖x‖ + I.length * (ρ*M) < R/2 := by
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hsize
      linarith [mul_nonneg hρ.le hM]
    obtain ⟨ha,hb⟩ := ih hprev
    let y := fun z => complexProgram (fun j => (charts j).flow) x z I
    have hh (z : Fin q → ℂ) (hz : z ∈ ball (0:Fin q → ℂ) ρ) :
        ‖z i‖ < ρ ∧ ‖y z‖ < R/2 := ⟨(norm_le_pi_norm z i).trans_lt (mem_ball_zero_iff.mp hz), (hb z hz).trans_lt hprev⟩
    refine ⟨fun z hz => ?_,fun z hz => ?_⟩
    · exact ((charts i).flow_analytic ((hh z hz).1.trans_le hδ) (hh z hz).2).comp
        (((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin q => ℂ) i).analyticAt _).prod (ha z hz))
    · have hd := (charts i).flow_displacement ((hh z hz).1.trans_le hδ) (hh z hz).2
      have hm := mul_le_mul_of_nonneg_right (hh z hz).1.le hM
      change ‖(charts i).flow (z i,y z)‖ ≤ _
      refine (norm_le_norm_sub_add _ (y z)).trans ?_
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      linarith [hb z hz]
end PredictiveMemory.LowerPulse
