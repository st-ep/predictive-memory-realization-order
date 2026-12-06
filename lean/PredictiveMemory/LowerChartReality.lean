import PredictiveMemory.LowerPulsePhysical

/-! The complex pulse chart follows the real dynamics at real data. Polynomial
coefficients commute with conjugation, and the Volterra path is unique. -/
noncomputable section
open Set Metric Filter MeasureTheory Complex
open scoped NNReal Topology ComplexConjugate
namespace PredictiveMemory.LowerPulse

def conjugatePath {n : ℕ} (y : PathState n) : PathState n :=
  fun i => ⟨fun t => conj (y i t), Complex.continuous_conj.comp (y i).continuous⟩

theorem conjugate_poly {n : ℕ} (x : Fin n → ℂ) (p : MvPolynomial (Fin n) ℝ) :
    conj (MvPolynomial.aeval x p) = MvPolynomial.aeval (fun i => conj (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp]

theorem PulseChart.real_path {n : ℕ} {Q : Fin n → MvPolynomial (Fin n) ℝ} {R δ B : ℝ}
    (C : PulseChart Q R δ B) (d : ℝ≥0) (x : State n)
    (hd : (d:ℝ)<δ) (hx : ‖complexify n x‖<R/2) (i : Fin n) (t : PulseTime) :
    ((C.path ((d:ℝ),complexify n x) i t).re : ℂ) = C.path ((d:ℝ),complexify n x) i t := by
  let y := C.path ((d:ℝ),complexify n x)
  have hy (i : Fin n) (s : PulseTime) := C.integral (d:ℝ) (complexify n x)
    ((Complex.norm_of_nonneg d.2).trans_lt hd) hx i s
  have eq := polynomial_integral_unique Q (d:ℝ) (complexify n x) (conjugatePath y) y (by
    intro v hv l s
    rcases hv with rfl|hv
    · change conj (y l s) = _
      have e := congrArg (fun z : ℂ => conj z) (hy l s)
      simp only [map_add,map_mul,show conj ((d:ℝ):ℂ)=(d:ℝ) from conj_ofReal _,complexify,
        ContinuousLinearMap.pi_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
        Complex.ofRealCLM_apply,conj_ofReal] at e
      apply e.trans
      congr 2
      have hc : Continuous (fun r => fieldValue Q (pathAt y r) l) := (continuous_apply l).comp
        ((continuous_iff_continuousAt.mpr (fun w => (fieldValue_analytic Q w).continuousAt)).comp (continuous_pathAt y))
      have hi := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
        (hc.intervalIntegrable (a:=0) (b:=s.val) (μ:=volume))
      change conj (∫ r in (0:ℝ)..s.val, fieldValue Q (pathAt y r) l) = _
      rw [←show _ = conj (∫ r in (0:ℝ)..s.val, fieldValue Q (pathAt y r) l) from hi]
      apply intervalIntegral.integral_congr
      intro r _
      exact conjugate_poly _ _
    · exact mem_singleton_iff.mp hv ▸ hy l s)
  have hconj : conj (y i t) = y i t := congrArg (fun v : PathState n => v i t) eq
  exact Complex.ext rfl (by simpa using (Complex.conj_eq_iff_im.mp hconj).symm)

end PredictiveMemory.LowerPulse
