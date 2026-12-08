import PredictiveMemory.BUpperDirectionalSampler
import PredictiveMemory.BUpperPhysicalExpansion

/-! Signed samples of normalized differential words, built by composing
real pulse operators while the unsampled suffix remains analytic. -/
noncomputable section
open Set Filter Metric Finset
open scoped Topology NNReal
namespace PredictiveMemory.Cubic

def probeInput (j : Fin 2) : Control 1 :=
  ⟨fun _ => (j.val:ℝ),fun _ => by change |(j.val:ℝ)| ≤ 1; rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast (show j.val ≤ 1 by omega)⟩

def probeSign (field probe : Fin 2) : ℝ :=
  if field=0 then (if probe=0 then 1 else 0) else (if probe=0 then -1 else 1)

theorem probeSign_bound (j i : Fin 2) : |probeSign j i| ≤ 1 := by fin_cases j <;> fin_cases i <;> norm_num [probeSign]

theorem probe_field_formula {n : ℕ} (U : NormalizedUnit n 1) (x : Control n)
    (g : Upper.CState n → ℂ) (j : Fin 2) :
    Upper.derivAlong U j g (Upper.complexify x.val) =
      ∑ l : Fin 2, (probeSign j l:ℂ)*fderiv ℂ g (Upper.complexify x.val) (Upper.complexify (U.field x.val (probeInput l))) := by
  have he (v : Control 1) : fderiv ℂ g (Upper.complexify x.val) (Upper.complexify (U.field x.val v)) =
      ∑ i : Fin 2, (Upper.channel v i:ℂ)*Upper.derivAlong U i g (Upper.complexify x.val) := by
    rw [Upper.field_decompose U x.2]
    simp [map_sum,map_smul,Upper.derivAlong]
  simp_rw [he]
  fin_cases j <;> simp [Fin.sum_univ_succ,probeSign,probeInput,Upper.channel]

structure PulseBank where
  N : ℕ
  duration : Fin N → ℝ≥0
  weight : Fin N → ℝ

def PulseBank.next {n : ℕ} (A : PulseBank) (U : NormalizedUnit n 1) (x : Control n)
    (l : Fin 2) (i : Fin A.N) : Control n :=
  ⟨constantPulse U x (probeInput l) (A.duration i),U.invariant _ _ _ (by unfold constantPulse; rw [U.initial]; exact x.2) (U.solves _ _ _ _)⟩

def PulseBank.sample (A : PulseBank) {n : ℕ} (U : NormalizedUnit n 1) (j : Fin 2) (H : Control n → ℂ) (x : Control n) : ℂ :=
  ∑ l : Fin 2, ∑ i : Fin A.N, ((probeSign j l*A.weight i:ℝ):ℂ)*H (A.next U x l i)

def PulseBank.word (A : PulseBank) {n : ℕ} (U : NormalizedUnit n 1) (g : Upper.CState n → ℂ) :
    List (Fin 2) → Control n → ℂ
  | [],x => g (Upper.complexify x.val)
  | j::w,x => A.sample U j (A.word U g w) x

/-- Total variation counts the labels before coincident states are merged. -/
def PulseBank.mass (A : PulseBank) : List (Fin 2) → ℝ
  | [] => 1
  | j::w => ∑ l : Fin 2, ∑ i : Fin A.N, |probeSign j l*A.weight i| *A.mass w

def PulseBank.normBound (A : PulseBank) := 2*∑ i, |A.weight i|

theorem PulseBank.normBound_nonneg (A : PulseBank) : 0 ≤ A.normBound := by unfold normBound; positivity

theorem PulseBank.mass_bound (A : PulseBank) (w : List (Fin 2)) : A.mass w ≤ A.normBound ^ w.length := by
  induction w with
  | nil => simp [mass]
  | cons j w ih =>
    calc
      _ ≤ ∑ _l : Fin 2, ∑ i : Fin A.N, |A.weight i| *A.normBound^w.length := by
            apply Finset.sum_le_sum
            intro l _
            apply Finset.sum_le_sum
            intro i _
            rw [abs_mul]
            apply (mul_le_mul_of_nonneg_left ih (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans
            exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) (probeSign_bound j l))
              (pow_nonneg A.normBound_nonneg _)
      _ = _ := by simp [← Finset.sum_mul,pow_succ,normBound]; ring

theorem PulseBank.sample_distance (A : PulseBank) {n : ℕ} (U : NormalizedUnit n 1) (j : Fin 2) (x : Control n)
    (F G : Control n → ℂ) {E : ℝ} (h : ∀ l i, ‖F (A.next U x l i)-G (A.next U x l i)‖ ≤ E) :
    ‖A.sample U j F x-A.sample U j G x‖ ≤ A.normBound*E := by
  simp only [sample,← Finset.sum_sub_distrib,←mul_sub]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _l : Fin 2, ∑ i : Fin A.N, |A.weight i| *E := by
          apply Finset.sum_le_sum
          intro l _
          apply (norm_sum_le ..).trans
          apply Finset.sum_le_sum
          intro i _
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
          exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (probeSign_bound j l)) (h l i) (norm_nonneg _) (abs_nonneg _)
    _ = _ := by simp [← Finset.sum_mul,normBound]; ring

theorem PulseBank.displacement (A : PulseBank) {n : ℕ} (U : NormalizedUnit n 1) (x : Control n) (l : Fin 2) (i : Fin A.N) :
    dist (A.next U x l i).val x.val ≤ 40*(A.duration i:ℝ) := by
  have h := dilated_displacement U (constantSignal (probeInput l)) x (A.duration i).2 (1:unitInterval)
  change dist (constantPulse U x (probeInput l) (A.duration i)) x.val ≤ _
  change dist (constantPulse U x (probeInput l) ((A.duration i:ℝ)*1)) x.val ≤ _ at h
  simpa only [mul_one] using h

end PredictiveMemory.Cubic
