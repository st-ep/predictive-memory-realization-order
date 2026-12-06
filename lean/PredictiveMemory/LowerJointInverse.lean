import PredictiveMemory.LowerWriteBall

/-! A sparse joint inverse assembled from local rows. Local first-coordinate
rows distinguish the sign types. One representative supplies the shared
transverse coordinates. Each row has at most n+1 nonzero entries. -/
noncomputable section
open Set Metric Matrix
namespace PredictiveMemory.LowerFamily
open LowerPulse

def localIndex {n k : ℕ} (ξ : Units n k) : Fin (n+1) → Fin (N n k+n) :=
  Fin.cases (firstIndex ξ) (transverseIndex n k)

theorem localIndex_eq {n k : ℕ} (v : Joint n k) (ξ : Units n k) (b : Fin (n+1)) :
    jointLocal v ξ b = v (localIndex ξ b) := by cases b using Fin.cases <;> rfl

def selectedUnit {n k : ℕ} (ξ₀ : Units n k) : Fin (N n k+n) → Units n k :=
  Fin.addCases (Fintype.equivFin _).symm (fun _ => ξ₀)

def selectedCoord (n k : ℕ) : Fin (N n k+n) → Fin (n+1) :=
  Fin.addCases (fun _ => 0) Fin.succ

theorem selectedIndex {n k : ℕ} (ξ₀ : Units n k) (i : Fin (N n k+n)) :
    localIndex (selectedUnit ξ₀ i) (selectedCoord n k i) = i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [localIndex,selectedUnit,selectedCoord,firstIndex,transverseIndex]

abbrev LocalRows (n k : ℕ) := Units n k → Matrix (Fin (n+1)) (Fin (n+1)) ℝ

def rowApply {n k : ℕ} (ξ₀ : Units n k) (Z : LocalRows n k) (v : Joint n k) (i : Fin (N n k+n)) : ℝ :=
  Z (selectedUnit ξ₀ i) (selectedCoord n k i) ⬝ᵥ jointLocal v (selectedUnit ξ₀ i)

def sparseInverse {n k : ℕ} (ξ₀ : Units n k) (Z : LocalRows n k) :
    WriteSpace (N n k+n) →L[ℝ] WriteSpace (N n k+n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (rowApply ξ₀ Z v.ofLp)
      map_add' := by
        intro x y
        ext i
        simp [rowApply,dotProduct, localIndex_eq,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        ext i
        simp [rowApply,dotProduct,localIndex_eq,Finset.mul_sum,mul_left_comm] }

theorem sparse_apply {n k : ℕ} (ξ₀ : Units n k) (Z : LocalRows n k) (v : WriteSpace (N n k+n)) (i) :
    sparseInverse ξ₀ Z v i = rowApply ξ₀ Z v.ofLp i := rfl

private theorem sparse_bound {n k : ℕ} (ξ₀ : Units n k) (Z : LocalRows n k) {B : ℝ}
    (hB : ∀ ξ i j, |Z ξ i j| ≤ B) (v : Joint n k) (i) :
    |rowApply ξ₀ Z v i| ≤ (n+1:ℝ)*B*‖v‖ := by
  unfold rowApply dotProduct
  calc
    _ ≤ ∑j, |Z (selectedUnit ξ₀ i) (selectedCoord n k i) j * jointLocal v (selectedUnit ξ₀ i) j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑_j : Fin (n+1), B*‖v‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul,localIndex_eq]
      exact mul_le_mul (hB _ _ _) (norm_le_pi_norm v _) (abs_nonneg _) ((abs_nonneg _).trans (hB ξ₀ 0 0))
    _ = _ := by simp; ring

theorem sparse_norm {n k : ℕ} (ξ₀ : Units n k) (Z : LocalRows n k) {B : ℝ}
    (hB₀ : 0≤B) (hB : ∀ ξ i j, |Z ξ i j| ≤ B) :
    ‖sparseInverse ξ₀ Z‖ ≤ Real.sqrt (N n k+n:ℕ)*((n+1:ℝ)*B) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have huv : ‖v.ofLp‖ ≤ ‖v‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => PiLp.norm_apply_le v j
  have hcoord (i) : ‖sparseInverse ξ₀ Z v i‖ ≤ (n+1:ℝ)*B*‖v‖ :=
    (sparse_bound ξ₀ Z hB v.ofLp i).trans (mul_le_mul_of_nonneg_left huv (by positivity))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑_i : Fin (N n k+n), ((n+1:ℝ)*B*‖v‖)^2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow]
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      ring

theorem sparse_id {n k : ℕ} (ξ₀ : Units n k) (v : Joint n k) (i) :
    rowApply ξ₀ (fun _ : Units n k => 1) v i = v i := by
  rw [rowApply]
  change ((1 : Matrix (Fin (n+1)) _ ℝ) *ᵥ jointLocal v (selectedUnit ξ₀ i)) (selectedCoord n k i) = _
  rw [one_mulVec,localIndex_eq,selectedIndex]

theorem sparse_injective {n k : ℕ} (ξ₀ : Units n k) (Z : LocalRows n k) {η : ℝ}
    (hη : 0≤η) (hsmall : (n+1:ℝ)*η < 1)
    (hne : ∀ ξ i j, |(Z ξ - 1) i j| ≤ η) : Function.Injective (sparseInverse ξ₀ Z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have he (i) : rowApply ξ₀ (fun ξ => Z ξ-1) v.ofLp i = -v i := by
    change (Z (selectedUnit ξ₀ i) (selectedCoord n k i) - (1 : Matrix (Fin (n+1)) _ ℝ) (selectedCoord n k i)) ⬝ᵥ _ = _
    rw [sub_dotProduct]
    change sparseInverse ξ₀ Z v i - rowApply ξ₀ (fun _ => 1) v.ofLp i = _
    rw [hv,sparse_id]; simp
  have hnorm : ‖v.ofLp‖ ≤ (n+1:ℝ)*η*‖v.ofLp‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    have h := sparse_bound ξ₀ (fun ξ => Z ξ-1) hne v.ofLp i
    rwa [he,abs_neg] at h
  have hzero : ‖v.ofLp‖ = 0 := by
    by_contra h
    have hpos := lt_of_le_of_ne (norm_nonneg v.ofLp) (Ne.symm h)
    nlinarith [mul_pos (sub_pos.mpr hsmall) hpos]
  exact (WithLp.ofLp_injective 2) (norm_eq_zero.mp hzero)

/-- An actual joint Jacobian isomorphism with the prescribed inverse rows
and the explicit Euclidean bound needed by the Gram argument. -/
theorem jointJacobian {n k : ℕ} (ξ₀ : Units n k) (Z : LocalRows n k) {B η : ℝ}
    (hB₀ : 0≤B) (hB : ∀ ξ i j, |Z ξ i j| ≤ B) (hη : 0≤η) (hsmall : (n+1:ℝ)*η<1)
    (hne : ∀ ξ i j, |(Z ξ-1) i j|≤η) :
    ∃ J : WriteSpace (N n k+n) ≃L[ℝ] WriteSpace (N n k+n),
      J.symm.toContinuousLinearMap = sparseInverse ξ₀ Z ∧
      ‖J.symm.toContinuousLinearMap‖ ≤ Real.sqrt (N n k+n:ℕ)*((n+1:ℝ)*B) := by
  let Zlin := (sparseInverse ξ₀ Z).toLinearMap
  have hi : Function.Injective Zlin := sparse_injective ξ₀ Z hη hsmall hne
  let J := (LinearEquiv.ofBijective Zlin ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  exact ⟨J.symm,rfl,sparse_norm ξ₀ Z hB₀ hB⟩

end PredictiveMemory.LowerFamily
