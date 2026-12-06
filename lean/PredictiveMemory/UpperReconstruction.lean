import PredictiveMemory.UpperAnalytic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Error propagation through the actual finite projected compositions. -/

noncomputable section
open Set Metric Real
open scoped NNReal BigOperators

namespace PredictiveMemory.Upper

theorem euclideanDist_isL2 {n : ℕ} (x y : State n) :
    euclideanDist x y = dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
  rw [EuclideanSpace.dist_eq, euclideanDist]
  simp [Real.dist_eq, sq_abs]

theorem euclidean_triangle {n : ℕ} (x y z : State n) :
    euclideanDist x z ≤ euclideanDist x y + euclideanDist y z := by
  simp only [euclideanDist_isL2]
  apply dist_triangle

theorem sup_le_euclidean {n : ℕ} (x y : State n) : dist x y ≤ euclideanDist x y := by
  apply (dist_pi_le_iff (Real.sqrt_nonneg _)).2
  intro j
  rw [Real.dist_eq]
  exact Real.abs_le_sqrt (Finset.single_le_sum (fun i _ => sq_nonneg (x i-y i)) (Finset.mem_univ j))

theorem coord_to_euclidean {n : ℕ} {x y : State n} {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ j, |x j-y j| ≤ η) : euclideanDist x y ≤ sqrt n * η := by
  unfold euclideanDist
  calc
    _ ≤ sqrt (∑ _ : Fin n, η^2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h j) 2)
    _ = _ := by simp [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hη]

def project {n : ℕ} (x : State n) : Control n :=
  ⟨fun j => (projIcc (-1:ℝ) 1 (by norm_num) (x j)).val,
   fun j => abs_le.mpr (projIcc (-1:ℝ) 1 (by norm_num) (x j)).property⟩

theorem project_fix {n : ℕ} (x : Control n) : project x.val = x := by
  ext j
  exact congrArg Subtype.val (projIcc_of_mem (by norm_num : (-1:ℝ) ≤ 1) (abs_le.mp (x.property j)))

theorem project_coord {n : ℕ} (x y : State n) (j : Fin n) :
    |(project x).val j-(project y).val j| ≤ |x j-y j| := by
  simpa [project, Real.dist_eq, Subtype.dist_eq] using
    (LipschitzWith.projIcc (by norm_num : (-1:ℝ) ≤ 1)).dist_le_mul (x j) (y j)

/-- An actual flow block with its duration and a.e. class of input. -/
structure Block (m : ℕ) where
  duration : ℝ≥0
  input : Input m

def advance {n m : ℕ} (U : NormalizedUnit n m) (b : Block m) (x : Control n) : Control n :=
  ⟨U.trajectory x.val x.property b.input b.duration,
   U.invariant b.input _ b.duration (by rw [U.initial]; exact x.property)
      (U.solves _ _ _ _)⟩

theorem advance_contracts {n m : ℕ} (U : NormalizedUnit n m) (b : Block m) (x y : Control n) :
    euclideanDist (advance U b x).val (advance U b y).val ≤
      exp (-(b.duration : ℝ)/2) * euclideanDist x.val y.val := by
  simpa [advance, U.initial] using U.contracts b.input
    (U.trajectory x.val x.property b.input) (U.trajectory y.val y.property b.input)
    0 b.duration (zero_le _) (by rw [U.initial]; exact x.property)
    (by rw [U.initial]; exact y.property) (U.solves _ _ _ _) (U.solves _ _ _ _)

def elapsed {m : ℕ} (blocks : List (Block m)) : ℝ≥0 := (blocks.map Block.duration).sum

/-- Both input lists are in forward chronological order. The approximate map
can be any block map meeting the uniform local estimate, including at a
partially written final block. -/
theorem reconstruction_error {n m : ℕ} (U : NormalizedUnit n m)
    (approx : Block m → Control n → State n) (blocks : List (Block m))
    {η : ℝ} (hη : 0 ≤ η)
    (hlocal : ∀ b ∈ blocks, ∀ x j, |(advance U b x).val j - approx b x j| ≤ η)
    (x y : Control n) :
    euclideanDist (blocks.foldl (fun z b => advance U b z) x).val
        (blocks.foldl (fun z b => project (approx b z)) y).val ≤
      exp (-(elapsed blocks : ℝ)/2) * euclideanDist x.val y.val +
        blocks.length * (sqrt n * η) := by
  induction blocks generalizing x y with
  | nil => simp [elapsed]
  | cons b bs ih =>
    have hcoord (j : Fin n) : |(advance U b y).val j-(project (approx b y)).val j| ≤ η := by
      have h := project_coord (advance U b y).val (approx b y) j
      rw [project_fix] at h
      exact h.trans (hlocal b (by simp) y j)
    have hstep := (euclidean_triangle (advance U b x).val (advance U b y).val
      (project (approx b y)).val).trans (add_le_add (advance_contracts U b x y) (coord_to_euclidean hη hcoord))
    have H := ih (fun b' hb => hlocal b' (List.mem_cons_of_mem b hb)) (advance U b x) (project (approx b y))
    let E := exp (-(elapsed bs : ℝ)/2)
    have hE : E ≤ 1 := exp_le_one_iff.mpr (by have := (elapsed bs).coe_nonneg; linarith)
    have hprod : E * exp (-(b.duration : ℝ)/2) = exp (-(elapsed (b::bs):ℝ)/2) := by
      rw [← exp_add]
      congr 1; simp [elapsed]; ring
    simp only [List.foldl_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    apply H.trans
    change E * _ + _ ≤ _
    calc
      _ ≤ E * (exp (-(b.duration : ℝ)/2)*euclideanDist x.val y.val + sqrt n*η)
         + bs.length*(sqrt n*η) := by gcongr
      _ ≤ _ := by
        rw [mul_add, ← mul_assoc, hprod]
        nlinarith only [mul_le_mul_of_nonneg_right hE (mul_nonneg (Real.sqrt_nonneg (n:ℝ)) hη)]

theorem mean_readout_error {n m : ℕ} (P : Ensemble n m)
    (x y : Fin P.population → Control n) {η : ℝ}
    (he : ∀ i, euclideanDist (x i).val (y i).val ≤ η) :
    |(∑ i, P.weight i * (P.unit i).readout (x i).val) -
      (∑ i, P.weight i * (P.unit i).readout (y i).val)| ≤ 160*η := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |P.weight i * (P.unit i).readout (x i).val -
                P.weight i * (P.unit i).readout (y i).val| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, P.weight i * (160*η) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul, abs_of_pos (P.weight_pos i)]
      apply mul_le_mul_of_nonneg_left _ (P.weight_pos i).le
      have h := (normalized_lipschitz (P.unit i).readout_holo).dist_le_mul
        _ (x i).property _ (y i).property
      calc
        _ ≤ 160 * dist (x i).val (y i).val := by simpa [Real.dist_eq] using h
        _ ≤ _ := mul_le_mul_of_nonneg_left ((sup_le_euclidean _ _).trans (he i)) (by norm_num)
    _ = _ := by rw [← Finset.sum_mul, P.weight_sum, one_mul]

end PredictiveMemory.Upper
