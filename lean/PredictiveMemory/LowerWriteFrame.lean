import PredictiveMemory.LowerWritable
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The adaptive Gram inequality controls the singular value of the
physical amplitude Jacobian after applying the terminal state Jacobian. -/
noncomputable section
open Set Metric Matrix
open scoped NNReal
namespace PredictiveMemory.LowerPulse
open LowerFamily

theorem energy_eq_sum {M : ℕ} (a : State M) (ws : List (State M)) :
    writingEnergy a ws = ∑i : Fin ws.length, (a ⬝ᵥ ws.get i)^2 := by
  unfold writingEnergy
  rw [←List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

theorem energy_smul {M : ℕ} (a : State M) (ws : List (State M)) (r : ℝ) :
    writingEnergy (r • a) ws = r^2*writingEnergy a ws := by
  simp [energy_eq_sum, smul_dotProduct,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem dot_self_euclidean {M : ℕ} (a : WriteSpace M) : a.ofLp ⬝ᵥ a.ofLp = ‖a‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct,Real.norm_eq_abs,pow_two]

theorem scaled_frame_bound {M : ℕ} {level : ℝ} (ws : List (State M))
    (h : ∀ a : State M, a ⬝ᵥ a=1 → level≤writingEnergy a ws) (a : WriteSpace M) :
    level*‖a‖^2 ≤ writingEnergy a.ofLp ws := by
  by_cases hz : a=0
  · subst a; simp [energy_eq_sum,dotProduct]
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hnorm : (‖a‖⁻¹ • a.ofLp) ⬝ᵥ (‖a‖⁻¹ • a.ofLp) = 1 := by
    rw [smul_dotProduct,dotProduct_smul,dot_self_euclidean]
    simp [smul_eq_mul, pow_two, hn]
  have h' := h _ hnorm
  rw [energy_smul] at h'
  have h'' := mul_le_mul_of_nonneg_right h' (sq_nonneg ‖a‖)
  apply h''.trans_eq
  field_simp

theorem writing_adjoint_lower {j M : ℕ} (ws : List (State M)) (hj : ws.length=j)
    (G : WriteSpace j →L[ℝ] WriteSpace M) (Jac : WriteSpace M ≃L[ℝ] WriteSpace M)
    {ell level D : ℝ} (hell : 0<ell) (hl : 0<level) (hD : 0<D)
    (hinv : ‖Jac.symm.toContinuousLinearMap‖≤D)
    (hcols : ∀ i : Fin ws.length, G (EuclideanSpace.single (i.cast hj) 1) =
      ell • Jac (WithLp.toLp 2 (ws.get i)))
    (frame : ∀ a : State M, a ⬝ᵥ a=1 → level≤writingEnergy a ws) :
    ∀v, (ell*Real.sqrt level/D)*‖v‖ ≤ ‖G.adjoint v‖ := by
  subst j
  intro v
  let y := Jac.toContinuousLinearMap.adjoint v
  have hJ : ‖v‖ ≤ D*‖y‖ := by
    by_cases hz : v=0
    · simp [hz,y]
    have h := real_inner_le_norm (Jac.symm v) y
    have he : inner ℝ (Jac.symm v) y = ‖v‖^2 := by
      rw [show inner ℝ (Jac.symm v) y = inner ℝ (Jac (Jac.symm v)) v from
        Jac.toContinuousLinearMap.adjoint_inner_right _ _, Jac.apply_symm_apply, real_inner_self_eq_norm_sq]
    rw [he] at h
    have h1 : ‖Jac.symm v‖ ≤ D*‖v‖ := (Jac.symm.toContinuousLinearMap.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hinv (norm_nonneg _))
    apply le_of_mul_le_mul_left (a:=‖v‖) _ (norm_pos_iff.mpr hz)
    calc
      _ = ‖v‖^2 := (sq _).symm
      _ ≤ ‖Jac.symm v‖ * ‖y‖ := h
      _ ≤ (D*‖v‖)*‖y‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = _ := by ring
  have hentry (i : Fin ws.length) : G.adjoint v i = ell * (y.ofLp ⬝ᵥ ws.get i) := by
    calc
      _ = inner ℝ (EuclideanSpace.single i 1) (G.adjoint v) := by simp [EuclideanSpace.inner_single_left]
      _ = inner ℝ (G (EuclideanSpace.single i 1)) v := G.adjoint_inner_right _ _
      _ = ell * inner ℝ (WithLp.toLp 2 (ws.get i)) y := by
        rw [show G (EuclideanSpace.single i 1) = _ from hcols i,real_inner_smul_left]
        congr 1
        exact (Jac.toContinuousLinearMap.adjoint_inner_right _ _).symm
      _ = _ := by simp [PiLp.inner_apply, dotProduct, ]
  have he : ‖G.adjoint v‖^2 = ell^2*writingEnergy y.ofLp ws := by
    rw [EuclideanSpace.norm_sq_eq,energy_eq_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Real.norm_eq_abs,sq_abs,hentry,mul_pow]
  have hframe := scaled_frame_bound ws frame y
  have hmaj : (ell*Real.sqrt level)*‖y‖ ≤ ‖G.adjoint v‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt hl.le,he,mul_assoc]
    exact mul_le_mul_of_nonneg_left hframe (sq_nonneg _)
  calc
    _ ≤ (ell*Real.sqrt level/D) * (D*‖y‖) := mul_le_mul_of_nonneg_left hJ (by positivity)
    _ = (ell*Real.sqrt level)*‖y‖ := by field_simp
    _ ≤ _ := hmaj

end PredictiveMemory.LowerPulse
