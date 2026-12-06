import PredictiveMemory.Model
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! The degree slab and sign cube used by the scalar-actuator population. -/

noncomputable section
open scoped BigOperators
open Finset
namespace PredictiveMemory.LowerFamily

/-- `n` is the number of transverse coordinates. The local dimension is `n+1`. -/
abbrev Index (n k : ℕ) := {a : Fin (n+1) → Fin (k + k / 4 + 1) //
  k ≤ ∑ i, (a i : ℕ) ∧ (∑ i, (a i : ℕ)) ≤ k + k / 4 ∧ 0 < (a 0 : ℕ)}

abbrev width (n k : ℕ) := (k / 4) / (n + 1)

private def boxIndex (n k : ℕ) (hk : 0 < k)
    (a : Fin (n+1) → Fin (width n k + 1)) : Index n k := by
  let f : Fin (n+1) → ℕ := fun i => (a i : ℕ) + if i = 0 then k else 0
  have hsum : (∑ i, f i) = (∑ i, (a i : ℕ)) + k := by simp [f, Finset.sum_add_distrib]
  have hle : (∑ i, (a i : ℕ)) ≤ k / 4 := calc
    _ ≤ ∑ _ : Fin (n+1), width n k := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (a i).isLt
    _ = (n+1) * width n k := by simp
    _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  refine ⟨fun i => ⟨f i, ?_⟩, ?_, ?_, ?_⟩
  · have hi := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  · change k ≤ ∑ i, f i; omega
  · change (∑ i, f i) ≤ k + k / 4; omega
  · change 0 < f 0; simp [f, hk]

/-- Two explicit bounds give the `k^(n+1)` growth at every fixed dimension. -/
theorem index_count (n k : ℕ) (hk : 0 < k) :
    (width n k + 1) ^ (n+1) ≤ Fintype.card (Index n k) ∧
    Fintype.card (Index n k) ≤ (k + k / 4 + 1) ^ (n+1) := by
  classical
  constructor
  · have hi : Function.Injective (boxIndex n k hk) := by
      intro a b h; funext i; apply Fin.ext
      have e := congrArg (fun v : Index n k => ((v.val i : Fin _) : ℕ)) h
      change (a i : ℕ) + _ = (b i : ℕ) + _ at e
      exact Nat.add_right_cancel e
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ hi
  · simpa [Fintype.card_fun] using Fintype.card_le_of_injective _
      (Subtype.val_injective (p := fun a : Fin (n+1) → Fin (k + k / 4 + 1) =>
        k ≤ ∑ i, (a i : ℕ) ∧ (∑ i, (a i : ℕ)) ≤ k + k / 4 ∧ 0 < (a 0 : ℕ)))

abbrev Sign (ι : Type*) := ι → Bool

def sign : Bool → ℝ | true => 1 | false => -1

def character {ι : Type*} (S : Finset ι) (ξ : Sign ι) : ℝ := ∏ i ∈ S, sign (ξ i)

@[simp] theorem abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]
@[simp] theorem sign_sq (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]

theorem sign_count (ι : Type*) [Fintype ι] [DecidableEq ι] : Fintype.card (Sign ι) = 2 ^ Fintype.card ι := by
  classical simp [Sign]

/-- Orthogonality of the rows of the real Walsh matrix, including the empty character. -/
theorem walsh_orthogonality {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ξ ζ : Sign ι) : (∑ S : Finset ι, character S ξ * character S ζ) =
    if ξ = ζ then (2 : ℝ) ^ Fintype.card ι else 0 := by
  classical
  simp only [character, ← Finset.prod_mul_distrib]
  have h := Fintype.prod_add (fun i : ι => sign (ξ i) * sign (ζ i)) (fun _ => (1 : ℝ))
  simp only [Finset.prod_const_one, mul_one] at h
  rw [← h]; split_ifs with he
  · subst ζ; simp; norm_num
  · have e : ∃ i, ξ i ≠ ζ i := by by_contra! hEq; exact he (funext hEq)
    obtain ⟨i, hi⟩ := e
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hv : ξ i <;> cases hw : ζ i <;> simp_all [sign]

/-- No normalization is applied to the character sums. -/
def walsh {ι : Type*} [Fintype ι] [DecidableEq ι] (a : Sign ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ ξ, a ξ * character S ξ

theorem walsh_energy {ι : Type*} [Fintype ι] [DecidableEq ι] (a : Sign ι → ℝ) :
    (∑ S, (walsh a S)^2) = (2 : ℝ) ^ Fintype.card ι * ∑ ξ, (a ξ)^2 := by
  classical
  calc
    _ = ∑ S : Finset ι, ∑ ξ, ∑ ζ, (a ξ * a ζ) * (character S ξ * character S ζ) := by
      simp only [walsh, sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro S _; apply Finset.sum_congr rfl; intro ξ _
      apply Finset.sum_congr rfl; intro ζ _; ring
    _ = ∑ ξ, ∑ ζ, (a ξ * a ζ) * ∑ S, character S ξ * character S ζ := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro ξ _
      rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ = _ := by
      simp only [walsh_orthogonality, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        if_true, Finset.mul_sum, sq]; apply Finset.sum_congr rfl; intro i _; ring

theorem exists_walsh_ge_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Sign ι → ℝ) (ha : ∑ ξ, (a ξ)^2 = 1) : ∃ S : Finset ι, 1 ≤ |walsh a S| := by
  classical
  by_contra! h
  have hh : (∑ S : Finset ι, (walsh a S)^2) < ∑ _ : Finset ι, (1 : ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty)
    intro S _; obtain ⟨hl,hr⟩ := abs_lt.mp (h S); nlinarith
  rw [walsh_energy, ha, mul_one] at hh
  simp [Fintype.card_finset] at hh

end PredictiveMemory.LowerFamily
