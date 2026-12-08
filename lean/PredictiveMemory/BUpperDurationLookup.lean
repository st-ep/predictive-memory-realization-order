import PredictiveMemory.BUpperIntegratedAtoms

/-! Turn on a decoded true word continuously at positive cell duration.
This makes every group correction exactly zero at its start, uniformly in
the stored details, at arbitrarily small cost on a short partial cell. -/
noncomputable section
open Set Finset
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

def durationWeight (κ d : ℝ) := min 1 (max 0 (d/κ))

theorem durationWeight_bounds (κ d : ℝ) : 0 ≤ durationWeight κ d ∧ durationWeight κ d ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

theorem durationWeight_regular (κ : ℝ) : LocallyLipschitz (durationWeight κ) :=
  ((show ContDiff ℝ 1 (fun x : ℝ => x/κ) by fun_prop).locallyLipschitz.const_max 0).const_min 1

@[simp] theorem durationWeight_zero (κ : ℝ) : durationWeight κ 0 = 0 := by simp [durationWeight]

theorem durationWeight_full {κ d : ℝ} (hκ : 0 < κ) (hd : κ ≤ d) : durationWeight κ d = 1 :=
  min_eq_left ((one_le_div hκ).mpr hd |>.trans (le_max_right _ _))

theorem atomRead_abs {N : ℕ} (p : State N) (f : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i) {E : ℝ} (h : ∀ i, |f i| ≤ E) :
    |atomRead p f| ≤ (∑ i,p i)*E := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by rw [abs_mul,abs_of_nonneg (hp i)]; exact mul_le_mul_of_nonneg_left (h i) (hp i)

theorem atomRead_smul {N : ℕ} (c : ℝ) (p : State N) (f : Fin N → ℝ) : atomRead (c • p) f = c*atomRead p f := by
  simp [atomRead,Finset.mul_sum,mul_assoc]

theorem gated_detail_accuracy {N q : ℕ} (μ p : State N) (f : Fin N → ℝ) {d κ E δ σ : ℝ}
    (hd : d ∈ Icc (0:ℝ) 1) (hκ : 0 < κ) (hE : 0 ≤ E) (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (hq : 0 < q)
    (hn : ∀ i, 0 ≤ μ i) (hm : ∑ i,μ i ≤ d^q) (hf : ∀ i, |f i| ≤ E)
    (hdec : |atomRead μ f-atomRead p f| ≤ 2*δ*(∑ i,μ i)+σ) :
    |atomRead μ f-atomRead (durationWeight κ d • p) f| ≤ 2*δ*(∑ i,μ i)+σ+κ*E := by
  rw [atomRead_smul]
  by_cases hlarge : κ ≤ d
  · rw [durationWeight_full hκ hlarge,one_mul]
    exact hdec.trans (le_add_of_nonneg_right (mul_nonneg hκ.le hE))
  · let z := durationWeight κ d
    have hz := durationWeight_bounds κ d
    have he : atomRead μ f - z*atomRead p f = z*(atomRead μ f-atomRead p f)+(1-z)*atomRead μ f := by ring
    rw [he]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hz.1,abs_of_nonneg (sub_nonneg.mpr hz.2)]
    have hpow : d^q ≤ d := by simpa using pow_le_pow_of_le_one hd.1 hd.2 hq
    have hx := (atomRead_abs μ f hn hf).trans (mul_le_mul_of_nonneg_right (hm.trans (hpow.trans (lt_of_not_ge hlarge).le)) hE)
    apply add_le_add
    · exact (mul_le_of_le_one_left (abs_nonneg _) hz.2).trans hdec
    · exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hz.1)).trans hx

end PredictiveMemory.Cubic
