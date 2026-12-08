import PredictiveMemory.BExperimentArray
import Mathlib.Analysis.PSeries

/-! The signed matched entries and the total loss from mismatched cycles.
Lower bounds on matched positive weights may differ between the two histories. -/
noncomputable section
open Real Set Filter
open scoped BigOperators
namespace PredictiveMemory.CubicExperiment
open Replay

private theorem mul_sign_abs (x : ℝ) : x*sign x = |x| := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [sign_of_neg h,abs_of_neg h]
  · simp
  · simp [sign_of_pos h,abs_of_pos h]

/-- Both opposite writes are multiplied by the same read sign. Their diagonal
contributions add, even when their two positive kernel weights differ. -/
theorem signed_matched_entry {x m plus minus : ℝ} (hp : m ≤ plus) (hm : m ≤ minus) :
    (2*m)*|x| ≤ plus*x*sign x - minus*(-x)*sign x := by
  calc
    _ ≤ (plus+minus)*|x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg x)
    _ = _ := by rw [← mul_sign_abs]; ring

/-- The paper's polynomial-bin root count gives the total matched gain
for every prepared write, including unsaturated and zero entries. -/
theorem matched_array_gain {M : ℕ} (hM : 4 ≤ M) (p : WriteSphere (M/4)) {m : ℝ} (hm : 0 ≤ m)
    (plus minus : Fin M → ℝ) (hp : ∀ i, m ≤ plus i) (hn : ∀ i, m ≤ minus i) :
    (3/2:ℝ)*M*m ≤ ∑ i, (plus i*entries p i*sign (entries p i) -
      minus i*(-entries p i)*sign (entries p i)) := by
  classical
  let sat := Finset.univ.filter (fun i : Fin M => |entries p i|=1)
  have ha : 3*(M:ℝ) ≤ 4*(sat.card:ℝ) := by exact_mod_cast saturated_three_quarters hM p
  have hh := mul_le_mul_of_nonneg_right ha hm
  have hs : ∑ i ∈ sat, (2*m)*|entries p i| = (sat.card:ℝ)*(2*m) := by
    calc
      _ = ∑ _i ∈ sat, (2*m) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2,mul_one]
      _ = _ := by simp [nsmul_eq_mul]
  have hsub : sat ⊆ Finset.univ := Finset.filter_subset _ _
  calc
    _ ≤ (sat.card:ℝ)*(2*m) := by linarith
    _ = _ := hs.symm
    _ ≤ ∑ i : Fin M, (2*m)*|entries p i| :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := Finset.sum_le_sum (fun i _ => signed_matched_entry (hp i) (hn i))


private def quartic (n : ℕ) : ℝ := 1/((n+1:ℕ):ℝ)^4

private theorem quartic_nonneg (n : ℕ) : 0 ≤ quartic n := by unfold quartic; positivity

private theorem quartic_sum (J : ℕ) : ∑ n ∈ Finset.range J, quartic n ≤ 2 := by
  have telescope (M : ℕ) : ∑ n ∈ Finset.range M,
      2*(1/((n+1:ℕ):ℝ)-1/((n+2:ℕ):ℝ)) = 2*(1-1/((M+1:ℕ):ℝ)) := by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ,ih]; ring
  have term (n : ℕ) : quartic n ≤ 2*(1/((n+1:ℕ):ℝ)-1/((n+2:ℕ):ℝ)) := by
    simp only [quartic,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    field_simp
    apply sub_nonneg.mp
    ring_nf
    positivity
  calc
    _ ≤ _ := Finset.sum_le_sum fun n _ => term n
    _ = _ := telescope J
    _ ≤ 2 := by linarith [show (0:ℝ) ≤ 1/((J+1:ℕ):ℝ) by positivity]

private theorem quartic_image {J : ℕ} (s : Finset (Fin J)) (f : Fin J → ℕ)
    (hi : Set.InjOn f s) (hf : ∀ j ∈ s, f j < J) : ∑ j ∈ s, quartic (f j) ≤ 2 := by
  have H : s.image f ⊆ Finset.range J := by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (hf _ hj)
  calc
    _ = ∑ n ∈ s.image f, quartic n := (Finset.sum_image hi).symm
    _ ≤ ∑ n ∈ Finset.range J, quartic n :=
      Finset.sum_le_sum_of_subset_of_nonneg H (fun n _ _ => quartic_nonneg n)
    _ ≤ 2 := quartic_sum J

/-- Uniform row sum of a translated quartic delay envelope. The estimate
has no factor for the number of cycles in a bank. -/
theorem quartic_row {J : ℕ} (i : Fin J) :
    ∑ j : Fin J, (if j < i then 1/(((i.val-j.val:ℕ):ℝ)^4)
      else if i < j then 1/(((j.val-i.val:ℕ):ℝ)^4) else 0) ≤ 4 := by
  classical
  let L := Finset.univ.filter fun j : Fin J => j < i
  let R := Finset.univ.filter fun j : Fin J => i < j
  let f (j : Fin J) := i.val-j.val-1
  let g (j : Fin J) := j.val-i.val-1
  have left : ∑ j ∈ L, quartic (f j) ≤ 2 := by
    apply quartic_image
    · intro j hj n hn he
      have hj' : j < i := (Finset.mem_filter.mp (show j ∈ L from hj)).2
      have hn' : n < i := (Finset.mem_filter.mp (show n ∈ L from hn)).2
      change j.val < i.val at hj'; change n.val < i.val at hn'
      apply Fin.ext
      dsimp [f] at he; omega
    · intro j hj; dsimp [f]; omega
  have right : ∑ j ∈ R, quartic (g j) ≤ 2 := by
    apply quartic_image
    · intro j hj n hn he
      have hj' : i < j := (Finset.mem_filter.mp (show j ∈ R from hj)).2
      have hn' : i < n := (Finset.mem_filter.mp (show n ∈ R from hn)).2
      change i.val < j.val at hj'; change i.val < n.val at hn'
      apply Fin.ext
      dsimp [g] at he; omega
    · intro j hj; dsimp [g]; omega
  have eqn : (∑ j : Fin J, (if j < i then 1/(((i.val-j.val:ℕ):ℝ)^4)
      else if i < j then 1/(((j.val-i.val:ℕ):ℝ)^4) else 0)) =
      (∑ j ∈ L, quartic (f j)) + ∑ j ∈ R, quartic (g j) := by
    dsimp only [L,R]
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy j i with h | rfl | h
    · simp [h,h.not_gt,quartic,f,show i.val-j.val-1+1 = i.val-j.val by
        change j.val < i.val at h; omega]
    · simp
    · simp [h,h.not_gt,quartic,g,show j.val-i.val-1+1 = j.val-i.val by
        change i.val < j.val at h; omega]
  linarith

/-- A displacement of at least Pn-4 with P≥8 costs no more than
16/(Pn)^4, even when the two active parts have different event times. -/
theorem separated_cycle_bound {P z H : ℝ} {n : ℕ} (hP : 8 ≤ P) (hn : 1 ≤ n)
    (h : P*n-4 ≤ |z-H|) : 1/(1+|z-H|)^4 ≤ 16/(P^4*(n:ℝ)^4) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hP' : 0 < P := by linarith
  have hN : 0 < (n:ℝ) := by linarith
  have hq : P*(n:ℝ)/2 ≤ 1+|z-H| := by nlinarith [mul_nonneg hP'.le (sub_nonneg.mpr hn')]
  have hd := pow_le_pow_left₀ (by positivity : 0 ≤ P*(n:ℝ)/2) hq 4
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hd]

end PredictiveMemory.CubicExperiment
