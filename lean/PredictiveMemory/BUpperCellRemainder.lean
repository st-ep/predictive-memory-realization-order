import PredictiveMemory.BUpperIntegratedAtoms
import PredictiveMemory.BUpperMeasuredWords

/-! Integration and moment reconstruction of a physical cell remainder.
The bounds include every partial cell. The test accuracy premise is used
only strictly before the observation or end of the cell. -/
noncomputable section
open Set Finset MeasureTheory Metric
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

theorem PulseBank.mass_nonneg (A : PulseBank) (w : List (Fin 2)) : 0 ≤ A.mass w := by
  induction w with
  | nil => norm_num [mass]
  | cons j w ih => exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) ih

theorem abs_wordSign (w : List (Fin 3)) : |wordSign w| = 1 := by
  induction w with
  | nil => simp [wordSign]
  | cons j w ih =>
    change |letterSign j * wordSign w| = 1
    simp only [abs_mul,ih,mul_one]
    unfold letterSign
    split_ifs <;> norm_num

theorem query_read_error (A : PulseBank) {N : ℕ} (w : List (Fin 2)) (τ : Observation 1)
    (x y : State N) (node : Fin N → Observation 1 → ℝ) {E : ℝ}
    (h : ∀ μ, |atomRead x (fun k => node k μ) - atomRead y (fun k => node k μ)| ≤ E) :
    |atomRead x (fun i => A.query w (node i) τ) - atomRead y (fun i => A.query w (node i) τ)| ≤ A.mass w*E := by
  unfold atomRead
  rw [← A.query_combination,← A.query_combination]
  exact A.query_distance w τ _ _ h

theorem branchSum_distance (f g : List (Fin 3) → ℝ) (k : ℕ) (p : List (Fin 3)) {E : ℝ}
    (hd : ∀ w, w.length = k+p.length → |f w-g w| ≤ E) :
    |branchSum f k p - branchSum g k p| ≤ 3^k*E := by
  induction k generalizing p with
  | zero => simpa [branchSum] using hd p (by simp)
  | succ k ih =>
    simp only [branchSum,←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _j : Fin 3, 3^k*E := Finset.sum_le_sum fun j _ =>
        ih (p++[j]) (fun w hw => hd w (by simp at hw; omega))
      _ = _ := by simp [pow_succ]; ring

/-- Replacing the remainder by the weighted pulse readout of one decoded
word measure. The true feedback may be arbitrary at the observation itself. -/
theorem decoded_word_remainder {n q N : ℕ} {A : PulseBank} {δ E τerr : ℝ}
    (rule : PhysicalWordRule n q A δ) (hδ : 0 ≤ δ) (hE : 0 ≤ E)
    (P : Ensemble n 1) (x : Fin P.population → Control n) (y : ℝ → Fin P.population → Control n)
    (τ : Observation 1) (g : Fin P.population → Upper.CState n → ℂ)
    (hg : ∀ i, DifferentiableOn ℂ (g i) (ball (Upper.complexify (x i).val) (pulseRange n)))
    (hb : ∀ i z, z ∈ ball (Upper.complexify (x i).val) (pulseRange n) → ‖g i z‖ ≤ 20)
    (hreal : ∀ i (z : Control n), dist z.val (x i).val < pulseRange n →
      g i (Upper.complexify z.val) = (unitTest (P.unit i) z τ : ℂ))
    (u : RawInput 1) (μ : ℝ → State N) (node : Fin N → Observation 1 → ℝ)
    (hμ : ∀ i s t, IntervalIntegrable (fun r => μ r i) volume s t)
    {a h : ℝ} (hh : 0 ≤ h) (hnear : ∀ s ∈ Ico a (a+h), ∀ i, dist (y s i).val (x i).val ≤ pulseRange n/8)
    (hs : ∀ s ∈ Ico a (a+h), (∀ i, 0 ≤ μ s i) ∧ ∑ i, μ s i = 1)
    (hd : ∀ s ∈ Ico a (a+h), ∀ i, 0 < μ s i → ∀ ξ, |jointTest P (y s) ξ - node i ξ| ≤ E)
    (w : List (Fin 3)) (hw : w.length ≤ q) (hw' : w ≠ []) (t : ℝ) (ht : t ∈ Icc a (a+h))
    (hI : ∀ v s, IntervalIntegrable (fun l => jointWord P g (physicalWord w) (y l)) volume v s)
    (decoded : State N) (hdec : ∀ ξ, |atomRead (integratedAtoms u μ a w t) (fun i => node i ξ) -
      atomRead decoded (fun i => node i ξ)| ≤ τerr) :
    |wordMoment u (fun l => wordSign w * jointWord P g (physicalWord w) (y l)) a w t -
      wordSign w * atomRead decoded (fun i => A.query (physicalWord w) (node i) τ)| ≤
      h^w.length*(δ+A.mass (physicalWord w)*E) + A.mass (physicalWord w)*τerr := by
  let f := fun i => A.query (physicalWord w) (node i) τ
  have hval v s : IntervalIntegrable (fun r => atomRead (μ r) f) volume v s := by
    change IntervalIntegrable (fun r => ∑ i, μ r i*f i) volume v s
    convert IntervalIntegrable.sum Finset.univ (fun i _ => (hμ i v s).mul_const (f i)) using 1
    ext r
    simp
  have he := wordMoment_distance u (fun l => jointWord P g (physicalWord w) (y l)) (fun s => atomRead (μ s) f)
    hI hval hh (add_nonneg hδ (mul_nonneg (A.mass_nonneg _) hE))
    (fun s hst => measured_word_estimate rule P x (y s) τ g hg hb hreal (hnear s hst) (physicalWord w)
      (by simpa [physicalWord] using hw) (μ s) node (hs s hst).1 (hs s hst).2 (hd s hst)) w t ht (.inl hw')
  rw [integratedAtoms_read u μ hμ f a w t] at he
  rw [wordMoment_scale,←mul_sub,abs_mul,abs_wordSign,one_mul]
  exact (abs_sub_le _ (atomRead (integratedAtoms u μ a w t) f) _).trans
    (add_le_add he (query_read_error A (physicalWord w) τ _ decoded node hdec))

end PredictiveMemory.Cubic
