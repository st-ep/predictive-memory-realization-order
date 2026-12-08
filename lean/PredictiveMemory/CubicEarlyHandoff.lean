import PredictiveMemory.CubicScoreRate
import PredictiveMemory.CubicRateSize

/-! The early part of the all-cut estimate. Each true or restarted rate
pays the absolute mass of each short window once, independently of the
cut, delay, period, and number of passes. -/
noncomputable section
open MeasureTheory Set Real Filter
open scoped NNReal ENNReal BigOperators
namespace PredictiveMemory.CubicExperiment.ScoreDesign
variable {k S : ℕ}

theorem leafRate_before_zero (D : ScoreDesign k S) (u : Input 1) (l : Fin S) {r : ℝ} (hr : r < 0) :
    D.leafRate u l r = 0 := by
  unfold leafRate
  apply integral_eq_zero_of_ae
  filter_upwards [] with x
  apply indicator_of_notMem
  intro hx
  obtain ⟨_,⟨h₀,h⟩,_⟩ := hx
  have hh := h₀.trans ((h 0).1.trans (h 0).2)
  rw [terminal_joinTimes] at hh
  linarith

theorem leafRate_intervalIntegrable (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (a b : ℝ) :
    IntervalIntegrable (D.leafRate u l) volume a b := by
  let T : ℝ≥0 := ⟨max (max a b) 0,le_max_right _ _⟩
  have h := (intervalIntegrable_iff_integrableOn_Icc_of_le (show (0:ℝ) ≤ T from T.2) enorm_ne_top).mp
    (D.leafRate_int u l T)
  have hf := (integrable_indicator_iff measurableSet_Icc).mpr h
  apply (intervalIntegrable_iff' enorm_ne_top).mpr
  apply (hf.integrableOn (s := uIcc a b)).congr_fun _ measurableSet_uIcc
  intro r hr
  have hT : r ≤ (T:ℝ) := hr.2.trans (le_max_left _ _)
  by_cases h0 : 0 ≤ r
  · exact indicator_of_mem (show r ∈ Icc (0:ℝ) T from ⟨h0,hT⟩) _
  · rw [D.leafRate_before_zero u l (lt_of_not_ge h0),indicator_of_notMem (fun h => h0 h.1)]

theorem rate_intervalIntegrable (D : ScoreDesign k S) (u : Input 1) (a b : ℝ) :
    IntervalIntegrable (D.rate u) volume a b := by
  rw [show D.rate u = ∑ l, D.leafRate u l by funext r; simp [rate]]
  exact IntervalIntegrable.sum Finset.univ (fun l _ => D.leafRate_intervalIntegrable u l a b)

/-- A uniform window mass for one leaf yields the same constant times S
for the signed rate of all leaves, on any shorter measurable-input window. -/
theorem rate_window (D : ScoreDesign k S) (u : Input 1) {τ M a b : ℝ}
    (hM : 0 ≤ M) (hab : a ≤ b) (hτ : b-a ≤ τ)
    (hm : ∀ (l : Fin S) (q : ℝ),
      (∫⁻ x in (fun x : Times k => atLabel x.2 (2*k)) ⁻¹' Icc (q-τ) q,D.pairDensity u l x) ≤ ENNReal.ofReal M) :
    (∫ r in a..b, |D.rate u r|) ≤ S*M := by
  have leaf (l : Fin S) : (∫ r in a..b, |D.leafRate u l r|) ≤ M := by
    rw [intervalIntegral.integral_of_le hab]
    apply (ENNReal.ofReal_le_ofReal_iff hM).mp
    have i := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (D.leafRate_intervalIntegrable u l a b).abs
    rw [ofReal_integral_eq_lintegral_ofReal i (.of_forall fun r => abs_nonneg _)]
    apply (lintegral_mono_set (show Ioc a b ⊆ Icc (b-τ) b from fun r hr => ⟨by linarith [hr.1],hr.2⟩)).trans
    exact (D.leafRate_window_le u l _ _).trans (hm l b)
  calc _ ≤ ∫ r in a..b, ∑ l, |D.leafRate u l r| :=
          intervalIntegral.integral_mono_on hab (D.rate_intervalIntegrable u a b).abs
            (by
              rw [show (fun r => ∑ l, |D.leafRate u l r|) = ∑ l, (fun r => |D.leafRate u l r|) by funext s; simp]
              exact IntervalIntegrable.sum Finset.univ (fun l _ => (D.leafRate_intervalIntegrable u l a b).abs))
            (fun r _ => Finset.abs_sum_le_sum_abs ..)
       _ = ∑ l, ∫ r in a..b, |D.leafRate u l r| :=
          intervalIntegral.integral_finset_sum (fun l _ => (D.leafRate_intervalIntegrable u l a b).abs)
       _ ≤ _ := (Finset.sum_le_sum fun l _ => leaf l).trans_eq (by simp)

/-- Cover an arbitrary bounded interval by n short windows without
charging the mass of a window twice. -/
theorem interval_mass_of_windows (f : ℝ → ℝ) (hi : ∀ a b, IntervalIntegrable f volume a b)
    {τ M : ℝ} (hτ : 0 < τ) (hM : 0 ≤ M)
    (short : ∀ a b : ℝ, a ≤ b → b-a ≤ τ → (∫ q in a..b, f q) ≤ M)
    (n : ℕ) (a b : ℝ) (hab : a ≤ b) (hlen : b-a ≤ n*τ) :
    (∫ q in a..b, f q) ≤ n*M := by
  induction n generalizing a b with
  | zero =>
    have he : a=b := by simpa using le_antisymm hab (by simpa using sub_nonpos.mp (by simpa using hlen))
    simp [he]
  | succ n ih =>
    by_cases hs : b-a ≤ τ
    · apply (short a b hab hs).trans
      exact le_mul_of_one_le_left hM (by exact_mod_cast n.succ_pos)
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hi a (b-τ)) (hi (b-τ) b)]
      have hh : b-τ-a ≤ n*τ := by push_cast at hlen; linarith
      apply (add_le_add (ih a (b-τ) (by linarith) hh)
        (short (b-τ) b (by linarith) (by linarith))).trans_eq
      push_cast; ring

/-- The real rate difference following any handoff over the first H units.
The cut time never enters the bound. -/
theorem early_cut_mass (D : ScoreDesign k S) {τ M : ℝ} (hτ : 0 < τ) (hM : 0 ≤ M)
    (hm : ∀ u (l : Fin S) (q : ℝ),
      (∫⁻ x in (fun x : Times k => atLabel x.2 (2*k)) ⁻¹' Icc (q-τ) q,D.pairDensity u l x) ≤ ENNReal.ofReal M)
    (T : ℝ≥0) (x : Past 1 T) (v : Input 1) {H t : ℝ} (hH : 0 ≤ H) (ht : 0 ≤ t) :
    (∫ q in (0:ℝ)..min t H, |D.rate (concat T x v) (T+q) - D.rate v q|) ≤
      2*(⌈H/τ⌉₊ : ℕ)*(S*M) := by
  let e := min t H
  let n := ⌈H/τ⌉₊
  let w := concat T x v
  have he : 0 ≤ e := le_min ht hH
  have len : e ≤ n*τ := (min_le_right _ _).trans ((div_le_iff₀ hτ).mp (Nat.le_ceil _))
  have bound (u) (a b : ℝ) (hab : a ≤ b) (hh : b-a=e) :
      (∫ r in a..b, |D.rate u r|) ≤ n*(S*M) := by
    apply interval_mass_of_windows _ (fun a b => (D.rate_intervalIntegrable u a b).abs) hτ
      (mul_nonneg (Nat.cast_nonneg' _) hM) (fun a b h h' => D.rate_window u hM h h' (hm u)) n a b hab
    exact hh ▸ len
  have i : IntervalIntegrable (fun q : ℝ => D.rate w (T+q)) volume 0 e := by
    simpa [add_comm (T:ℝ)] using (D.rate_intervalIntegrable w (0+T:ℝ) (e+T:ℝ)).comp_add_right T
  have j := D.rate_intervalIntegrable v 0 e
  apply (intervalIntegral.integral_mono_on he (i.sub j).abs (i.abs.add j.abs) (fun q _ => abs_sub _ _)).trans
  rw [intervalIntegral.integral_add i.abs j.abs,intervalIntegral.integral_comp_add_left (fun r => |D.rate w r|)]
  simp only [add_zero]
  apply (add_le_add (bound w T (T+e) (le_add_of_nonneg_right he) (by ring)) (bound v 0 e he (by ring))).trans_eq
  ring

end PredictiveMemory.CubicExperiment.ScoreDesign
