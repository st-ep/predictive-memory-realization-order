import PredictiveMemory.UpperBlockScheme
import PredictiveMemory.UpperShift
import PredictiveMemory.FiniteOrders

/-! The bank readout composes projected block maps for the known population;
it is a continuous function of the finite register vector. -/
noncomputable section
open Set Metric Real
open scoped NNReal
namespace PredictiveMemory.Upper
variable {n m d M : ℕ} {δ η : ℝ}

def BlockScheme.reconstruct (S : BlockScheme n m d δ η) (U : NormalizedUnit n m)
    (q : Fin M → State d) : ℕ → Control n
  | 0 => ⟨0,zero_mem_cube _⟩
  | i+1 => project (S.decode U (if hi : i<M then q ⟨i,hi⟩ else S.I) (S.reconstruct U q i))

theorem BlockScheme.continuous_reconstruct (S : BlockScheme n m d δ η) (U : NormalizedUnit n m)
    (i : ℕ) : Continuous (fun q : Fin M → State d => S.reconstruct U q i) := by
  induction i with
  | zero => exact continuous_const
  | succ i ih =>
    have hq : Continuous (fun q : Fin M → State d => if hi : i<M then q ⟨i,hi⟩ else S.I) := by
      by_cases h : i<M <;> simp [h,continuous_apply,continuous_const]
    exact project_lipschitz.continuous.comp ((S.continuous_decode U).comp (hq.prodMk ih))

def BlockScheme.readWindow (S : BlockScheme n m d δ η) (P : Ensemble n m) (q : Fin M → State d) : ℝ :=
  ∑ i, P.weight i*(P.unit i).readout (S.reconstruct (P.unit i) q M).val

theorem BlockScheme.continuous_window (S : BlockScheme n m d δ η) (P : Ensemble n m) :
    Continuous (S.readWindow (M:=M) P) := by
  apply continuous_finset_sum
  intro i _
  exact continuous_const.mul ((continuousOn_iff_continuous_restrict.mp
    (normalized_lipschitz (P.unit i).readout_holo).continuousOn).comp (S.continuous_reconstruct _ _))

/-- One modulus applies to every partial and completed record in this bank,
and to every time at which these records are read. -/
theorem BlockScheme.window_modulus (S : BlockScheme n m d δ η) (P : Ensemble n m)
    (M : ℕ) {R ε : ℝ} (hε : 0 < ε) : ∃ σ : ℝ, 0 < σ ∧ ∀ q q' : Fin M → State d,
      (∀ i, ‖q i‖ ≤ R) → (∀ i, dist (q i) (q' i) ≤ σ) →
        |S.readWindow P q - S.readWindow P q'| < ε := by
  let B := closedBall (0 : Fin M → State d) (max 0 R+1)
  obtain ⟨s,hs,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : Fin M → State d) (max 0 R+1)).uniformContinuousOn_of_continuous
      (S.continuous_window P).continuousOn) ε hε
  refine ⟨min 1 (s/2),lt_min zero_lt_one (half_pos hs),?_⟩
  intro q q' hq hq'
  have hdist := (dist_pi_le_iff (le_min zero_le_one (half_pos hs).le)).2 hq'
  have hr : dist q 0 ≤ max 0 R := by
    rw [dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (le_max_left ..)).2 fun i => (hq i).trans (le_max_right ..)
  have hqB : q ∈ B := (hr.trans (by linarith : max 0 R ≤ max 0 R + 1))
  have hq'B : q' ∈ B := by
    change dist q' 0 ≤ _
    have htri := dist_triangle q' q 0
    rw [dist_comm q' q] at htri
    linarith [min_le_left (1:ℝ) (s/2)]
  exact hmod q hqB q' hq'B (hdist.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hs)))

def trueState (U : NormalizedUnit n m) (u : Input m) (t : ℝ≥0) : Control n :=
  ⟨U.trajectory 0 (zero_mem_cube n) u t, U.invariant u _ t
    (by rw [U.initial]; exact zero_mem_cube n) (U.solves _ _ _ _)⟩

theorem BlockScheme.window_state_error (S : BlockScheme n m d δ η) (U : NormalizedUnit n m)
    (u : Input m) (times : ℕ → ℝ≥0) (q : Fin M → State d) (hη : 0 ≤ η)
    (hmono : Monotone times) (hδ : ∀ i < M, ((times (i+1)-times i : ℝ≥0):ℝ) ≤ δ)
    (hcode : ∀ i : Fin M, q i = S.ideal (shiftInput u (times i)) (times (i.val+1) - times i : ℝ≥0)) :
    ∀ i ≤ M, euclideanDist (trueState U u (times i)).val (S.reconstruct U q i).val ≤
      exp (-((times i:ℝ)-(times 0:ℝ))/2) * euclideanDist (trueState U u (times 0)).val 0 +
        i*(sqrt n*η) := by
  intro i
  induction i with
  | zero => intro _; simp [BlockScheme.reconstruct]
  | succ i ih =>
    intro hM
    have hi : i<M := by omega
    let t := times (i+1)-times i
    let v := shiftInput u (times i)
    let block : Block m := ⟨t,v⟩
    let y := S.reconstruct U q i
    let x := trueState U u (times i)
    have hle := hmono (Nat.le_succ i)
    have hadd : times i + t = times (i+1) := add_tsub_cancel_of_le hle
    obtain ⟨hmem,hs⟩ := physical_step U u (times i) t
    rw [← NNReal.coe_add,hadd] at hs
    have hflow : (trueState U u (times (i+1))).val = (advance U block x).val := hs
    have hloc (j : Fin n) : |(advance U block y).val j - S.decode U (q ⟨i,hi⟩) y j| ≤ η := by
      rw [hcode ⟨i,hi⟩]
      exact S.approx U y v t (hδ i hi) j
    have hproj (j : Fin n) : |(advance U block y).val j - (S.reconstruct U q (i+1)).val j| ≤ η := by
      have hh := project_coord (advance U block y).val (S.decode U (q ⟨i,hi⟩) y) j
      rw [project_fix] at hh
      simpa [BlockScheme.reconstruct,hi,y] using hh.trans (hloc j)
    rw [hflow]
    apply (euclidean_triangle _ (advance U block y).val _).trans
    apply (add_le_add (advance_contracts U block x y) (coord_to_euclidean hη hproj)).trans
    have ht : (t:ℝ) = (times (i+1):ℝ) - (times i:ℝ) := NNReal.coe_sub hle
    have hE : exp (-(t:ℝ)/2) ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.2) (by norm_num))
    have hp : exp (-(t:ℝ)/2) * exp (-((times i:ℝ)-(times 0:ℝ))/2) =
        exp (-((times (i+1):ℝ)-(times 0:ℝ))/2) := by rw [← exp_add,ht]; congr 1; ring
    have hh := mul_le_mul_of_nonneg_left (ih (by omega)) (exp_pos (-(t:ℝ)/2)).le
    change exp (-(t:ℝ)/2)*euclideanDist x.val y.val + _ ≤ _
    push_cast
    rw [← hp]
    dsimp only [x,y] at *
    nlinarith only [hh, mul_le_mul_of_nonneg_right hE (mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (mul_nonneg (sqrt_nonneg (n:ℝ)) hη))]

theorem BlockScheme.window_output_error (S : BlockScheme n m d δ η) (P : Ensemble n m)
    (u : Input m) (times : ℕ → ℝ≥0) (q : Fin M → State d) (hη : 0 ≤ η)
    (hmono : Monotone times) (hδ : ∀ i < M, ((times (i+1)-times i : ℝ≥0):ℝ) ≤ δ)
    (hcode : ∀ i : Fin M, q i = S.ideal (shiftInput u (times i)) (times (i.val+1) - times i : ℝ≥0))
    {H : ℝ} (hstart : times 0 = 0 ∨ H/2 ≤ (times M:ℝ) - (times 0:ℝ)) :
    |S.readWindow P q - output P u (times M)| ≤ 160*sqrt n*(exp (-H/4) + M*η) := by
  rw [abs_sub_comm]
  apply (mean_readout_error P (fun i => trueState (P.unit i) u (times M))
    (fun i => S.reconstruct (P.unit i) q M) (η:=sqrt n*(exp (-H/4)+(M:ℝ)*η)) ?_).trans_eq
  · ring
  intro i
  have h := S.window_state_error (P.unit i) u times q hη hmono hδ hcode M le_rfl
  apply h.trans
  rcases hstart with hz|hH
  · rw [hz]
    simp only [trueState,NNReal.coe_zero,NormalizedUnit.initial,euclideanDist,Pi.zero_apply,
      sub_zero,zero_pow (by decide : 2≠0),Finset.sum_const_zero,sqrt_zero,mul_zero,zero_add]
    nlinarith [mul_nonneg (sqrt_nonneg (n:ℝ)) (exp_pos (-H/4)).le]
  · have hN : euclideanDist (trueState (P.unit i) u (times 0)).val 0 ≤ sqrt n := by
      simpa using coord_to_euclidean zero_le_one (x:=(trueState (P.unit i) u (times 0)).val) (y:=0)
        (fun j => by simpa using (trueState (P.unit i) u (times 0)).property j)
    have he := exp_le_exp.mpr (by linarith : -((times M:ℝ)-(times 0:ℝ))/2 ≤ -H/4)
    nlinarith [mul_le_mul he hN (Real.sqrt_nonneg _) (exp_pos _).le]

end PredictiveMemory.Upper
