import PredictiveMemory.BUpperCoarseLookup

/-! Regularized decoding of a coarse record at arbitrary partial durations,
including arbitrarily short cells. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

/-- Address zero is the constant coefficient and can be inserted by the
lookup law. All other levels are divided by a strictly positive duration. -/
def normalizeCoarse (q : ℕ) (κ t : ℝ) (z : State (4^q)) : State (4^q) := fun k =>
  if k.val = 0 then 1 else z k / (max t 0 + κ)^(decodeAddress q k.val).length

theorem normalizeCoarse_regular (q : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    LocallyLipschitz (fun p : ℝ × State (4^q) => normalizeCoarse q κ p.1 p.2) := by
  apply locallyLipschitz_fin; intro k
  by_cases hk : k.val=0
  · simpa [normalizeCoarse,hk] using (LocallyLipschitz.const (α:=ℝ × State (4^q)) (1:ℝ))
  · let l := (decodeAddress q k.val).length
    let d (s : ℝ) := max s 0+κ
    have hd : LocallyLipschitz d := LipschitzWith.id.locallyLipschitz.max_const 0 |>.add (LocallyLipschitz.const κ)
    have hpos s : 0 < d s := add_pos_of_nonneg_of_pos (le_max_right _ _) hκ
    have hlocal : LocallyLipschitz (fun p : ℝ × State (4^q) => (p.2 k,d p.1)) :=
      ((LipschitzWith.eval (α:=fun _ : Fin (4^q) => ℝ) k).locallyLipschitz.comp LipschitzWith.prod_snd.locallyLipschitz).prodMk
        (hd.comp LipschitzWith.prod_fst.locallyLipschitz)
    let f (p : ℝ × ℝ) := p.1/p.2^l
    intro x
    have hc : ContDiffAt ℝ 1 f (x.2 k,d x.1) := contDiffAt_fst.div (contDiffAt_snd.pow _) (pow_ne_zero _ (hpos _).ne')
    obtain ⟨C,V,hV,hC⟩ := hc.exists_lipschitzOnWith
    obtain ⟨J,S,hS,hJ⟩ := hlocal x
    let g := fun p : ℝ × State (4^q) => (p.2 k,d p.1)
    refine ⟨C*J,S ∩ g ⁻¹' V,inter_mem hS (hlocal.continuous.continuousAt hV),?_⟩
    simpa only [normalizeCoarse,if_neg hk] using hC.comp (hJ.mono inter_subset_left) ((mapsTo_preimage g V).mono_left inter_subset_right)

private theorem ratio_pow {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (l : ℕ) : 1-r^l ≤ l*(1-r) := by
  rw [←geom_sum_mul_neg]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hr')
  calc ∑ i ∈ Finset.range l, r^i ≤ ∑ _i ∈ Finset.range l, (1:ℝ) := Finset.sum_le_sum fun i _ => pow_le_one₀ hr hr'
       _ = _ := by simp

/-- The normalization is uniformly accurate after the initial duration cutoff.
The actual input and the number of realized population units never enter the
choices of the regularization scale κ or the required register precision e. -/
theorem normalizeCoarse_accuracy (q : ℕ) {a₀ ν : ℝ} (ha₀ : 0 < a₀) (ha₀' : a₀ ≤ 1) (hν : 0 < ν) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ e : ℝ, 0 < e ∧ ∀ (u : RawInput 1) (a t : ℝ), a₀ ≤ t →
    ∀ z : State (4^q), (∀ k : WordAddress q, k.val ≠ 0 →
      |z k-wordMoment u (fun _ => 1) a (decodeAddress q k.val) (t+a)| ≤ e) →
      dist (normalizeCoarse q κ t z) (cellSignature q (rescaledRaw u a t)) ≤ ν := by
  let κ := (ν/2)*a₀/((q:ℝ)+1)
  let e := (ν/2)*a₀^q
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have he : 0 < e := by dsimp [e]; positivity
  refine ⟨κ,hκ,e,he,fun u a t ht z hz => ?_⟩
  let den := t+κ
  let r := t/den
  have ht' := ha₀.trans_le ht
  have hdenPos : 0 < den := add_pos ht' hκ
  have hlow : a₀ ≤ den := by dsimp [den]; linarith
  have hrr : 0 ≤ r := div_nonneg ht'.le hdenPos.le
  have hr' : r ≤ 1 := (div_le_one hdenPos).mpr (le_add_of_nonneg_right hκ.le)
  have hdiff : 1-r ≤ κ/a₀ := by
    have heq : 1-r = κ/den := by dsimp [r,den]; field_simp; ring
    rw [heq]; exact div_le_div_of_nonneg_left hκ.le ha₀ hlow
  have hbudget : (q:ℝ)*(κ/a₀) ≤ ν/2 := by
    apply (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one : (q:ℝ) ≤ q+1) (div_nonneg hκ.le ha₀.le)).trans_eq
    dsimp [κ]; field_simp
  apply (dist_pi_le_iff hν.le).mpr
  intro k
  by_cases hk : k.val=0
  · have hdec : decodeAddress q 0 = [] := by cases q <;> simp [decodeAddress]
    simp [normalizeCoarse,cellSignature,hk,hdec,wordMoment,hν.le]
  · let l := (decodeAddress q k.val).length
    let S := cellSignature q (rescaledRaw u a t) k
    have hl : l ≤ q := decodeAddress_length ..
    have hb : |S| ≤ 1 := (norm_le_pi_norm _ k).trans (signature_bound q _)
    have hD := wordMoment_rescale u a t (decodeAddress q k.val) 1
    rw [mul_one] at hD
    have hrec : |z k-t^l*S| ≤ e := hD ▸ hz k hk
    have hden : a₀^q ≤ den^l := (pow_le_pow_of_le_one ha₀.le ha₀' hl).trans (pow_le_pow_left₀ ha₀.le hlow l)
    have herr : |(z k - t^l*S)/den^l| ≤ ν/2 := by
      rw [abs_div,abs_of_pos (pow_pos hdenPos l),div_le_iff₀ (pow_pos hdenPos l)]
      exact hrec.trans (mul_le_mul_of_nonneg_left hden (half_pos hν).le)
    have hbias : |(r^l-1)*S| ≤ ν/2 := by
      rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr (pow_le_one₀ hrr hr')),neg_sub]
      apply (mul_le_of_le_one_right (sub_nonneg.mpr (pow_le_one₀ hrr hr')) hb).trans
      exact (ratio_pow hrr hr' l).trans ((mul_le_mul (Nat.cast_le.mpr hl) hdiff (sub_nonneg.mpr hr') (Nat.cast_nonneg _)).trans hbudget)
    rw [Real.dist_eq,normalizeCoarse,if_neg hk,max_eq_left ht'.le]
    change |z k/den^l-S| ≤ ν
    have hsplit : z k/den^l-S = (z k-t^l*S)/den^l + (r^l-1)*S := by
      dsimp [r]; rw [div_pow]; field_simp; ring
    rw [hsplit]; linarith only [abs_add_le ((z k-t^l*S)/den^l) ((r^l-1)*S),herr,hbias]

end PredictiveMemory.Cubic
