import PredictiveMemory.BPhysicalWeightedSeries
import PredictiveMemory.BPhysicalRealMasks

/-! Joint frequency truncation, with the exponential tail charged once for
the total frequency of a tuple of Fourier atoms. -/
noncomputable section
open Real Finset
namespace PredictiveMemory.BPhysical.ModeProducts
open MaskSpectrum WeightedSeries

/-- Relative errors accumulate additively; each factor can have its own budget. -/
theorem prod_error {ι : Type*} (s : Finset ι) (f g C e : ι → ℝ)
    (hC : ∀ i, 0 ≤ C i) (he : ∀ i, 0 ≤ e i) (hf : ∀ i, |f i| ≤ C i)
    (hg : ∀ i, |g i| ≤ C i) (hd : ∀ i, |f i-g i| ≤ e i*C i) :
    |(∏ i ∈ s,f i)-∏ i ∈ s,g i| ≤ (∑ i ∈ s,e i)*∏ i ∈ s,C i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [prod_insert hi,sum_insert hi]
    set F := ∏ j ∈ s, f j
    set G := ∏ j ∈ s, g j
    have mF : |F| ≤ ∏ j ∈ s, C j := by
      unfold F; rw [Finset.abs_prod]
      exact prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => hf j
    have h₁ := mul_le_mul (hd i) mF (abs_nonneg F) (mul_nonneg (he i) (hC i))
    have h₂ := mul_le_mul (hg i) ih (abs_nonneg (F-G)) (hC i)
    rw [show f i*F-g i*G = (f i-g i)*F+g i*(F-G) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    linarith only [h₁,h₂]

abbrev Limited (B : ℕ) := {m : Mode // m ∈ modes B}
abbrev Tuple (B : ℕ) (J : Type*) (slots : J → ℕ) := (j : J) → Fin (slots j) → Limited B

instance {B : ℕ} {J : Type*} [Fintype J] {slots : J → ℕ} : Fintype (Tuple B J slots) := by
  classical
  unfold Tuple; infer_instance

def frequencySum {B : ℕ} {J : Type*} [Fintype J] {slots : J → ℕ} (x : Tuple B J slots) : ℕ :=
  ∑ j, ∑ i, frequency (x j i).val

def coefficient {B : ℕ} {J : Type*} [Fintype J] {slots : J → ℕ} (w : (j : J) → Fin (slots j) → Mode → ℝ)
    (x : Tuple B J slots) : ℝ := ∏ j, ∏ i, w j i (x j i).val

private theorem sum_weight {ι : Type*} (s : Finset ι) (k : ι → ℕ) {c β : ℝ}
    (hc : 0 ≤ c) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hβ₀ : β ≠ 0) :
    weight c β (∑ i ∈ s,k i) ≤ ∏ i ∈ s,weight c β (k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weight,zero_rpow hβ₀]
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact (weight_add hc hβ hβ' ..).trans (mul_le_mul_of_nonneg_left ih (exp_pos _).le)

/-- A weighted coefficient budget independent of the number of tuples. -/
theorem tuple_mass {B : ℕ} {J : Type*} [Fintype J] {slots : J → ℕ} (w : (j : J) → Fin (slots j) → Mode → ℝ)
    {M c β : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) (hβ' : β ≤ 1)
    (hw : ∀ j i, (∑ m : Limited B, |w j i m.val| * weight c β (frequency m.val)) ≤ M) :
    (∑ x : Tuple B J slots, |coefficient w x| * weight c β (frequencySum x)) ≤ M^(∑ j, slots j) := by
  classical
  let U := fun j (i : Fin (slots j)) (m : Limited B) => |w j i m.val| * weight c β (frequency m.val)
  have pos (j) (i : Fin (slots j)) (m : Limited B) : 0 ≤ U j i m :=
    mul_nonneg (abs_nonneg _) (exp_pos _).le
  have hx (x : Tuple B J slots) :
      |coefficient w x| * weight c β (frequencySum x) ≤ ∏ j, ∏ i, U j i (x j i) := by
    simp only [coefficient,Finset.abs_prod,U,prod_mul_distrib]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => prod_nonneg fun _ _ => abs_nonneg _)
    apply (sum_weight _ _ hc hβ.le hβ' hβ.ne').trans
    exact prod_le_prod (fun _ _ => (exp_pos _).le) fun _ _ => sum_weight _ _ hc hβ.le hβ' hβ.ne'
  apply (sum_le_sum (fun x _ => hx x)).trans
  change (∑ x : (j : J) → Fin (slots j) → Limited B, ∏ j, ∏ i, U j i (x j i)) ≤ _
  rw [←Fintype.prod_sum (fun j (v : Fin (slots j) → Limited B) => ∏ i, U j i (v i))]
  simp_rw [←Fintype.prod_sum (fun i m => U _ i m)]
  rw [←Finset.prod_pow_eq_pow_sum]
  apply prod_le_prod (fun _ _ => prod_nonneg fun _ _ => sum_nonneg fun _ _ => pos ..)
  intro j _
  calc
    _ ≤ ∏ _i : Fin (slots j), M := prod_le_prod (fun _ _ => sum_nonneg fun _ _ => pos ..) (fun i _ => hw j i)
    _ = _ := by simp

/-- The same joint budget controls the discarded tuples against any real
test bounded by V, uniformly over both spans and the states at their ends. -/
theorem joint_tail {B : ℕ} {J : Type*} [Fintype J] {slots : J → ℕ} (w : (j : J) → Fin (slots j) → Mode → ℝ)
    {M c β V : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) (hβ' : β ≤ 1) (hV : 0 ≤ V)
    (hw : ∀ j i, (∑ m : Limited B, |w j i m.val| * weight c β (frequency m.val)) ≤ M)
    (g : Tuple B J slots → ℝ) (hg : ∀ x, |g x| ≤ V) :
    |(∑ x, coefficient w x*g x)-∑ x with frequencySum x ≤ B, coefficient w x*g x| ≤
      (V*exp (-c*(B:ℝ)^β))*M^(∑ j, slots j) := by
  classical
  let z := exp (-c*(B:ℝ)^β)
  have hz : 0 ≤ z := (exp_pos _).le
  rw [←sum_filter_add_sum_filter_not univ (fun x : Tuple B J slots => frequencySum x ≤ B),add_sub_cancel_left]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ x ∈ univ.filter (fun x : Tuple B J slots => ¬frequencySum x ≤ B),
          (V*z)*(|coefficient w x| * weight c β (frequencySum x)) := by
      apply sum_le_sum
      intro x hx
      have hf : B ≤ frequencySum x := (lt_of_not_ge (mem_filter.mp hx).2).le
      have hp := rpow_le_rpow (Nat.cast_nonneg B : (0:ℝ) ≤ B) (by exact_mod_cast hf : (B:ℝ) ≤ frequencySum x) hβ.le
      have h1 : 1 ≤ z*weight c β (frequencySum x) := by
        dsimp [z,weight]; rw [←exp_add]
        exact one_le_exp (by linarith [mul_le_mul_of_nonneg_left hp hc])
      rw [abs_mul]
      calc
        _ ≤ |coefficient w x| * V := mul_le_mul_of_nonneg_left (hg x) (abs_nonneg _)
        _ ≤ (|coefficient w x| * V) * (z*weight c β (frequencySum x)) :=
          le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) hV) h1
        _ = _ := by ring
    _ ≤ ∑ x, (V*z)*(|coefficient w x| * weight c β (frequencySum x)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ =>
        mul_nonneg (mul_nonneg hV hz) (mul_nonneg (abs_nonneg _) (exp_pos _).le))
    _ ≤ _ := by
      rw [←mul_sum]; exact mul_le_mul_of_nonneg_left (tuple_mass w hc hβ hβ' hw) (mul_nonneg hV hz)

end PredictiveMemory.BPhysical.ModeProducts
