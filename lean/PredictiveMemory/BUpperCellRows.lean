import PredictiveMemory.BUpperFiniteCorrection
import PredictiveMemory.BUpperRowTransport

/-! One finite signed physical history row for the difference of the true
and frozen-coarse remainders. Its variation has exactly one factor of the
cell volume and one factor of the signed pulse mass. -/
noncomputable section
open Set Finset Metric
open scoped NNReal Topology
namespace PredictiveMemory.Cubic.HistoryRow
open PredictiveMemory.Cubic

def branches (r : List (Fin 3) → HistoryRow) : ℕ → List (Fin 3) → HistoryRow
  | 0,p => r p
  | k+1,p => combine (fun _ : Fin 3 => 1) (fun j => branches r k (p++[j]))

theorem read_branches (r : List (Fin 3) → HistoryRow) (k : ℕ) (p : List (Fin 3)) (f : History 1 → ℝ) :
    read (branches r k p) f = branchSum (fun w => read (r w) f) k p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => simp only [branches,read_combine,ih,branchSum,one_mul]

theorem variation_branches (r : List (Fin 3) → HistoryRow) (k : ℕ) (p : List (Fin 3)) {M : ℝ}
    (hm : ∀ w, w.length=k+p.length → variation (r w) ≤ M) : variation (branches r k p) ≤ 3^k*M := by
  induction k generalizing p with
  | zero => simpa [branches] using hm p (by simp)
  | succ k ih =>
    simp only [branches,variation_combine,abs_one,one_mul]
    calc
      _ ≤ ∑ _j : Fin 3, 3^k*M := Finset.sum_le_sum fun j _ =>
        ih (p++[j]) (fun w h => hm w (by simp at h; omega))
      _ = _ := by simp [pow_succ]; ring

def cellRow {N K : ℕ} (A : PulseBank) (node : Fin N → History 1) (p : List (Fin 3) → State N)
    (p₀ : State N) (u : RawInput 1) (d : ℝ≥0) (tick : Fin K → unitInterval) (b : List (Fin 3) → State K)
    (q : ℕ) : HistoryRow :=
  branches (fun w => detailedRow A node (p w) w ++ scale (-1) (coarseRow A node p₀ u d tick (b w) w)) q []

theorem finite_cell_rows {κ : ℝ} (hκ : 0 < κ) :
    ∃ (K : ℕ) (tick : Fin K → unitInterval), ∀ (u : RawInput 1), ∃ b : List (Fin 3) → State K,
    ∀ {n N : ℕ} (P : Ensemble n 1) (A : PulseBank) (node : Fin N → History 1) (q : ℕ), 0 < q →
    ∀ (d : ℝ≥0) (p : List (Fin 3) → State N) (p₀ : State N), (∀ w i, 0 ≤ p w i) → (∀ i, 0 ≤ p₀ i) →
    ∀ (W M M₀ : ℝ), (∀ w : List (Fin 2), w.length=q → A.mass w ≤ W) →
      (∀ w : List (Fin 3), w.length=q → ∑ i,p w i ≤ M) → (∑ i,p₀ i ≤ M₀) →
      let r := cellRow A node p p₀ u d tick b q
      variation r ≤ 3^q*((M+(d:ℝ)^q*M₀)*W) ∧ ∀ τ : Observation 1,
        |branchSum (fun w => trueWordCorrection A P (fun i => jointReached P (node i)) p τ w -
            coarseWordCorrection A P (fun i => jointReached P (node i)) p₀ (coarseInput u d) d τ w) q [] -
            read r (test P τ)| ≤
          3^q*((d:ℝ)^q*M₀*(W*(6400*Real.sqrt n)*(d:ℝ)*κ)) := by
  obtain ⟨K,tick,H⟩ := finite_coarse_rows hκ
  refine ⟨K,tick,fun u => ?_⟩
  classical
  let b := fun w : List (Fin 3) => if hw : w=[] then (0:State K) else (H u w hw).choose
  refine ⟨b,fun P A node q hq d p p₀ hp hp₀ W M M₀ hW hM hM₀ => ?_⟩
  let z := fun i => jointReached P (node i)
  have M₀pos : 0 ≤ M₀ := (Finset.sum_nonneg fun i _ => hp₀ i).trans hM₀
  constructor
  · apply variation_branches
    intro w hw
    have hlen : w.length=q := by simpa using hw
    have hw' : w ≠ [] := by intro hh; simp [hh] at hlen; omega
    have hlen' : (physicalWord w).length=q := by simp [physicalWord,hlen]
    have HB := (H u w hw').choose_spec
    have hbval : b w = (H u w hw').choose := dif_neg hw'
    have e := coarseRow_mass A node p₀ u d tick (b w) w hp₀ (by rw [hbval]; exact HB.1) (by rw [hbval]; exact HB.2.1)
    rw [variation_append,variation_scale,detailedRow_mass _ _ _ (hp w),abs_neg,abs_one,one_mul]
    rw [hlen] at e
    have hpow : 0 ≤ (d:ℝ)^q := pow_nonneg d.coe_nonneg _
    apply (add_le_add (mul_le_mul_of_nonneg_right (hM w hlen) (A.mass_nonneg _)) e).trans
    have h₁ := mul_le_mul_of_nonneg_left hM₀ hpow
    have h₂ := (Finset.sum_nonneg fun i _ => hp w i).trans (hM w hlen)
    nlinarith only [mul_le_mul_of_nonneg_right h₁ (A.mass_nonneg (physicalWord w)),
      mul_le_mul_of_nonneg_left (hW _ hlen') (add_nonneg h₂ (mul_nonneg hpow M₀pos))]
  · intro τ
    rw [cellRow,read_branches]
    apply branchSum_distance
    intro w hw
    have hlen : w.length=q := by simpa using hw
    have hw' : w ≠ [] := by intro hh; simp [hh] at hlen; omega
    have hlen' : (physicalWord w).length=q := by simp [physicalWord,hlen]
    have Hco := (H u w hw').choose_spec.2.2 P A node p₀ hp₀ d τ
    rw [read_append,read_scale,detailedRow_read,neg_one_mul,←sub_eq_add_neg,sub_sub_sub_cancel_left,abs_sub_comm]
    change |coarseWordCorrection A P z p₀ (coarseInput u d) d τ w - read (coarseRow A node p₀ u d tick (b w) w) (test P τ)| ≤ _
    rw [show b w = (H u w hw').choose from dif_neg hw']
    apply Hco.trans
    rw [hlen]
    apply mul_le_mul (mul_le_mul_of_nonneg_left hM₀ (pow_nonneg d.coe_nonneg _)) _ (by positivity [A.mass_nonneg (physicalWord w)]) (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hW _ hlen') (by positivity)) d.coe_nonneg) hκ.le

end PredictiveMemory.Cubic.HistoryRow
