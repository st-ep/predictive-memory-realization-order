import PredictiveMemory.BUpperHistoryRows

/-! At one group boundary positive and negative physical history atoms are
projected once. The same compressed rows may be used through arbitrarily
many later coarse blocks without spending another projection tolerance. -/
noncomputable section
open Set Finset Metric
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

def ChordLibrary.history {n : ℕ} {P : Ensemble n 1} {δ : ℝ} {T : ℝ≥0} {a b : Past 1 T}
    (lib : ChordLibrary P δ a b) (i : Fin lib.N) : History 1 := ⟨T,chordPast a b (lib.parameter i)⟩

def ChordLibrary.exactWeights {n : ℕ} {P : Ensemble n 1} {δ : ℝ} {T : ℝ≥0} {a b : Past 1 T}
    (lib : ChordLibrary P δ a b) (c : History 1) := lib.weights (fun j => test P (lib.query j) c)

theorem ChordLibrary.exact_projection {n : ℕ} {P : Ensemble n 1} {δ : ℝ} {T : ℝ≥0} {a b : Past 1 T}
    (lib : ChordLibrary P δ a b) (hδ : 0 ≤ δ) (c : History 1) (τ : Observation 1) :
    |test P τ c - atomRead (lib.exactWeights c) (fun i => test P τ (lib.history i))| ≤ 10*δ := by
  let p := lib.exactWeights c
  have hp : ∑ i, p i=1 := lib.probability _
  have hn i : 0 ≤ p i := lib.nonneg _ i
  have he : test P τ c = ∑ i, p i*test P τ c := by rw [←Finset.sum_mul,hp,one_mul]
  unfold atomRead
  nth_rw 1 [he]
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i, p i * (10*δ) := by
          apply Finset.sum_le_sum
          intro i _
          change |p i*test P τ c-p i*test P τ (lib.history i)| ≤ _
          rw [←mul_sub,abs_mul,abs_of_nonneg (hn i)]
          rcases (lib.nonneg (fun j => test P (lib.query j) c) i).eq_or_lt with hi|hi
          · change 0 = p i at hi
            simp [←hi]
          · apply mul_le_mul_of_nonneg_left _ (lib.nonneg _ _)
            rw [abs_sub_comm]
            exact lib.support c _ (fun _ => by simpa using hδ) i hi τ
    _ = _ := by rw [←Finset.sum_mul,hp,one_mul]

namespace HistoryRow

def signMass (positive : Bool) (a : ℝ) := max (if positive then a else -a) 0

theorem signMass_nonneg (b : Bool) (a : ℝ) : 0 ≤ signMass b a := le_max_right _ _

theorem signMass_difference (a : ℝ) : signMass true a - signMass false a = a := by
  rcases le_total 0 a with h|h <;> simp [signMass,h,neg_nonneg.mpr,neg_nonpos.mpr]

theorem signMass_sum (a : ℝ) : signMass true a + signMass false a = |a| := by
  rcases le_total 0 a with h|h <;> simp [signMass,h,neg_nonneg.mpr,neg_nonpos.mpr,abs_of_nonneg,abs_of_nonpos]

def project {N : ℕ} (p : History 1 → State N) (sign : Bool) : HistoryRow → State N
  | [] => 0
  | a::r => fun i => signMass sign a.1 * p a.2 i + project p sign r i

theorem project_nonneg {N : ℕ} (p : History 1 → State N) (hn : ∀ c i, 0 ≤ p c i)
    (sign : Bool) (r : HistoryRow) (i : Fin N) : 0 ≤ project p sign r i := by
  induction r with
  | nil => exact le_rfl
  | cons a r ih => exact add_nonneg (mul_nonneg (signMass_nonneg ..) (hn ..)) ih

theorem project_variation {N : ℕ} (p : History 1 → State N) (hs : ∀ c, ∑ i, p c i=1) (r : HistoryRow) :
    (∑ i, project p true r i) + ∑ i, project p false r i = variation r := by
  induction r with
  | nil => simp [project,variation]
  | cons a r ih =>
    simp only [project,Finset.sum_add_distrib,←Finset.mul_sum,hs,mul_one,variation,List.map_cons,List.sum_cons]
    unfold variation at ih
    linarith only [ih,signMass_sum a.1]

theorem project_error {N : ℕ} (p : History 1 → State N) (f : History 1 → ℝ)
    (g : Fin N → ℝ) {e : ℝ} (hp : ∀ c, |f c - atomRead (p c) g| ≤ e) (r : HistoryRow) :
    |read r f - (atomRead (project p true r) g-atomRead (project p false r) g)| ≤ variation r * e := by
  induction r with
  | nil => simp [read,atomRead,project,variation]
  | cons a r ih =>
    have h (b : Bool) : atomRead (project p b (a::r)) g = signMass b a.1 * atomRead (p a.2) g + atomRead (project p b r) g := by
      simp [atomRead,project,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
    have hs := signMass_difference a.1
    rw [h,h]
    change |(a.1*f a.2+read r f) - _| ≤ (|a.1|+variation r)*e
    rw [show (a.1*f a.2+read r f) - (signMass true a.1 * atomRead (p a.2) g + atomRead (project p true r) g -
        (signMass false a.1 * atomRead (p a.2) g + atomRead (project p false r) g)) =
        a.1*(f a.2-atomRead (p a.2) g) + (read r f-(atomRead (project p true r) g-atomRead (project p false r) g)) by
      linear_combination -(atomRead (p a.2) g)*hs]
    rw [add_mul]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hp a.2) (abs_nonneg _)) ih

/-- One projection and two positive-moment decodes over the entire suffix.
The allowance 2σ pays once for each sign even for a zero-mass group. -/
theorem compressed_group {n : ℕ} {P : Ensemble n 1} {δ σ : ℝ} {T : ℝ≥0} {a b : Past 1 T}
    (lib : ChordLibrary P δ a b) (hδ : 0 ≤ δ) (r : HistoryRow) (row : Bool → State lib.N)
    (hdec : ∀ sign (τ : Observation 1), let m := project lib.exactWeights sign r
      |atomRead m (fun i => test P τ (lib.history i)) - atomRead (row sign) (fun i => test P τ (lib.history i))| ≤
        2*δ*(∑ i, m i)+σ) (τ : Observation 1) :
    let f := fun i => test P τ (lib.history i)
    |read r (test P τ) - (atomRead (row true) f-atomRead (row false) f)| ≤ 12*δ*variation r+2*σ := by
  let f := fun i => test P τ (lib.history i)
  let m := fun sign => project lib.exactWeights sign r
  have H := project_error lib.exactWeights (test P τ) f (fun c => lib.exact_projection hδ c τ) r
  have hp := hdec true τ
  have hn := hdec false τ
  have hm := project_variation lib.exactWeights (fun c => lib.probability _) r
  have hd : |(atomRead (m true) f-atomRead (m false) f)-(atomRead (row true) f-atomRead (row false) f)| ≤
      (2*δ*(∑ i, m true i)+σ) + (2*δ*(∑ i, m false i)+σ) := by
    rw [show ∀ x y z w : ℝ, (x-y)-(z-w) = (x-z)-(y-w) by intros; ring]
    exact (abs_sub ..).trans (add_le_add hp hn)
  apply (abs_sub_le _ (atomRead (m true) f-atomRead (m false) f) _).trans ((add_le_add H hd).trans _)
  change (∑ i, m true i)+(∑ i,m false i)=variation r at hm
  nlinarith only [congrArg (2*δ*·) hm]

end HistoryRow
end PredictiveMemory.Cubic
