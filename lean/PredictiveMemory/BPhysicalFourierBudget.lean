import PredictiveMemory.BPhysicalDetectorSignals

/-! One finite-band budget for the four real masks, used both in the Newton
rows and at the two continuously driven filtered inputs. -/
noncomputable section
open Set Real Finset
namespace PredictiveMemory.BPhysical.MaskSpectrum
open WeightedSeries ModeProducts
structure Budget (p : ℕ) (R : ℝ) where
  c : ℝ
  c_pos : 0 < c
  M : ℝ
  M_ge : 1 ≤ M
  summable : ∀ x, |x| ≤ R → ∀ k,
    Summable (fun m : Mode => |scalarCoeff p x k m| * weight c (Gevrey.order p)⁻¹ (frequency m))
  total : ∀ x, |x| ≤ R → ∀ k,
    (∑' m : Mode, |scalarCoeff p x k m| * weight c (Gevrey.order p)⁻¹ (frequency m)) ≤ M
  expand : ∀ x, |x| ≤ R → ∀ k, ∀ s ∈ Set.Icc (-2:ℝ) 2, ∀ v ∈ Set.Icc (-2:ℝ) 2,
    HasSum (fun m : Mode => scalarCoeff p x k m * scalarWave m s v) (atom p x k s v)

def budget (p : ℕ) (R : ℝ) : Budget p R := by
  classical
  let h := real_masks p R
  exact {
    c := h.choose
    c_pos := h.choose_spec.1
    M := h.choose_spec.2.choose
    M_ge := h.choose_spec.2.choose_spec.1
    summable := fun x hx k => (h.choose_spec.2.choose_spec.2 x hx k).1
    total := fun x hx k => (h.choose_spec.2.choose_spec.2 x hx k).2.1
    expand := fun x hx k => (h.choose_spec.2.choose_spec.2 x hx k).2.2 }

namespace Budget
variable {p : ℕ} {R : ℝ} (A : Budget p R) {x : ℝ} (hx : |x| ≤ R)
include hx

theorem finite_weight (k : Kind) (B : ℕ) :
    (∑ m : Limited B, |scalarCoeff p x k m.val| * weight A.c (Gevrey.order p)⁻¹ (frequency m.val)) ≤ A.M := by
  rw [Finset.sum_coe_sort (modes B) (fun m => |scalarCoeff p x k m| * weight A.c (Gevrey.order p)⁻¹ (frequency m))]
  exact ((A.summable x hx k).sum_le_tsum (modes B) (fun _ _ => mul_nonneg (abs_nonneg _) (exp_pos _).le)).trans (A.total x hx k)

theorem finite_mass (k : Kind) (B : ℕ) : (∑ m : Limited B, |scalarCoeff p x k m.val|) ≤ A.M := by
  apply (sum_le_sum (fun (m : Limited B) _ => le_mul_of_one_le_right (abs_nonneg (scalarCoeff p x k m.val))
    (weight_ge_one A.c_pos.le (Gevrey.order p)⁻¹ (frequency m.val)))).trans (A.finite_weight hx k B)

theorem value_bound (k : Kind) {s v : ℝ} (hs : s ∈ Set.Icc (-2:ℝ) 2) (hv : v ∈ Set.Icc (-2:ℝ) 2) :
    |atom p x k s v| ≤ A.M := by
  let f := fun m : Mode => scalarCoeff p x k m*scalarWave m s v
  have h : HasSum f (atom p x k s v) := A.expand x hx k s hs v hv
  rw [←h.tsum_eq,←Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm h.summable.norm).trans
  apply (h.summable.norm.tsum_le_tsum (hg:=A.summable x hx k) _).trans (A.total x hx k)
  intro m
  dsimp [f]; rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((scalarWave_bound ..).trans (weight_ge_one A.c_pos.le _ _)) (abs_nonneg _)

theorem finite_error (k : Kind) {s v : ℝ} (hs : s ∈ Set.Icc (-2:ℝ) 2) (hv : v ∈ Set.Icc (-2:ℝ) 2) (B : ℕ) :
    |atom p x k s v-∑ m : Limited B, scalarCoeff p x k m.val*scalarWave m.val s v| ≤
      exp (-A.c*(B:ℝ)^(Gevrey.order p)⁻¹)*A.M := by
  rw [Finset.sum_coe_sort (modes B) (fun m => scalarCoeff p x k m*scalarWave m s v)]
  exact truncation A.c_pos.le (inv_nonneg.mpr (zero_le_one.trans (Gevrey.Family.order_one p))) (A.summable x hx k)
    (A.total x hx k) (fun m => scalarWave_bound ..) (A.expand x hx k s hs v hv) B

end Budget
end PredictiveMemory.BPhysical.MaskSpectrum

namespace PredictiveMemory.BPhysical.DetectorSignals
open MaskSpectrum ModeProducts WeightedSeries

def weights {J : Type*} {slots : J → ℕ} (p : ℕ) (x : ℝ) (pick : (j : J) → Fin (slots j) → Bool) :=
  fun j (i : Fin (slots j)) => scalarCoeff p x (kind (pick j i))

theorem truncate {p B : ℕ} {R x : ℝ} (A : Budget p R) (hx : |x| ≤ R) (u : Input 1)
    {J : Type*} [Fintype J] {slots : J → ℕ} (pick : (j : J) → Fin (slots j) → Bool)
    (l r : J → ℝ) {D : ℝ} (hD : 0 ≤ D) (hl : ∀ j, 0 ≤ l j) (hr : ∀ j, l j ≤ r j) (hd : ∀ j, r j-l j ≤ D) :
    |(∏ j, ∫ t in l j..r j, ∏ i, trueAtom p x u (pick j i) t) -
      ∑ z : Tuple B J slots with frequencySum z ≤ B, coefficient (weights p x pick) z*
        waveProduct (fun j i => trueWave p x u (pick j i)) l r z| ≤
      ((∑ j, slots j : ℕ)+1:ℝ)*exp (-A.c*(B:ℝ)^(Gevrey.order p)⁻¹)*D^(Fintype.card J)*A.M^(∑ j, slots j) := by
  have hp := Gevrey.Family.order_one p
  apply truncate_monomial (weights p x pick) (fun j i => trueWave p x u (pick j i)) _ l r
    (zero_le_one.trans A.M_ge) hD A.c_pos.le (inv_pos.mpr (zero_lt_one.trans_le hp)) (inv_le_one_of_one_le₀ hp)
    (fun j i => A.finite_weight hx _ B) (fun j i => A.finite_mass hx _ B) hr hd
    (fun j i => trueAtom_cont ..) (fun j i m => trueWave_cont ..) (fun _ _ _ _ => scalarWave_bound ..)
  · intro j i t ht
    obtain ⟨hs,hv⟩ := data_box p x u (pick j i) ((hl j).trans ht.1)
    exact A.value_bound hx _ hs hv
  · intro j i t ht
    obtain ⟨hs,hv⟩ := data_box p x u (pick j i) ((hl j).trans ht.1)
    exact A.finite_error hx _ hs hv B

end PredictiveMemory.BPhysical.DetectorSignals
