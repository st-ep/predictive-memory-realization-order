import PredictiveMemory.BExperimentBankRuns
import PredictiveMemory.BExperimentBankOrders

/-! The numerical hypotheses for executing both physical lanes hold at
every sufficiently large size for the tree's actual logarithmic widths. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace PredictiveMemory.CubicExperiment.Packing
open Calendar PreparedPath

theorem exponent_mono {a : ℝ} (s : Scales a) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ s.k) :
    s.widthExponent i ≤ s.widthExponent j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (s.widths j (by omega)).1.le

theorem scaled_widths_mono {a : ℝ} (s : Scales a) {N : ℕ} (hN : 1 ≤ N) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ s.k) :
    width s N j ≤ width s N i := by
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (neg_le_neg (exponent_mono s hij hj))

/-- Powers of `T` times any width vanish, quantified at the fixed design
depth and for the exact definition T=(log N)^4. -/
theorem margin_width_tendsto {a : ℝ} (s : Scales a) (q j : ℕ) (hj : j ≤ s.k) :
    Tendsto (fun N => (margin N)^q*width s N j) atTop (𝓝 0) := by
  have hp : 0 < s.widthExponent j := by
    have h := exponent_mono s (Nat.zero_le _) hj
    rw [s.first_width] at h; linarith
  have ht := ((isLittleO_log_rpow_rpow_atTop (4*q:ℕ) hp).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (0:ℝ) ≤ N := Nat.cast_nonneg _
  simp only [Function.comp_apply,rpow_natCast,margin,width,← pow_mul,rpow_neg hN',div_eq_mul_inv]

theorem lane_settings_eventually {a lo root lane : ℝ} (s : Scales a) (hl : 0 < lane) (hl' : lane ≤ 1/20)
    (hsite : Icc lo (lo+root) ⊆ Ioo (-lane) lane) :
    ∀ᶠ N : ℕ in atTop, ∀ {S : ℕ} (D : ScoreDesign s.k S),
      PatchGeometry D (margin N) lo root → D.width=width s N →
      D.velocityWidth=margin N*width s N 0 → LaneSettings D (margin N) lo root lane := by
  have hlog : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hT : ∀ᶠ N in atTop, max 1 (1/(20*lane)) ≤ margin N := by
    have hx := hlog.eventually_ge_atTop (max 1 (1/(20*lane)))
    filter_upwards [hx] with N hn
    exact hn.trans (show log (N:ℝ) ≤ margin N from by
      unfold margin; simpa using pow_le_pow_right₀ ((le_max_left ..).trans hn) (show 1 ≤ 4 by decide))
  have hsingle (jj : Fin (s.k+1)) : ∀ᶠ N in atTop,
      (∀ τ t, |(markerPulse lane τ (margin N*width s N jj/lane)).drive t| ≤ 1/4) ∧
      ∀ τ t, |(markerPulse lane τ (margin N*width s N jj/lane)).displacement t| ≤ width s N jj/8 := by
    let j := jj.val
    have hj : j ≤ s.k := by dsimp [j]; omega
    have h₁ : Tendsto (fun N => margin N*width s N j/lane) atTop (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · simpa using (margin_width_tendsto s 1 j hj).div_const lane
      · filter_upwards [hT,eventually_ge_atTop 1] with N hn hN
        have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
        exact div_pos (mul_pos (by linarith [(le_max_left (1:ℝ) (1/(20*lane))).trans hn]) (rpow_pos_of_pos hN' _)) hl
    have h₂ := (margin_width_tendsto s 2 j hj).eventually (gt_mem_nhds (by positivity : 0 < lane/900))
    filter_upwards [h₁.eventually (marker_drive_bound hl hl'),h₁.eventually (marker_shift_envelope hl),h₂,eventually_ge_atTop 1] with N hm hs he hN
    have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
    exact ⟨hm,fun τ t => marker_displacement_small (w:=width s N j) hl (rpow_pos_of_pos hN' _) (by change margin N^2*width s N j < lane/900 at he; linarith) (hs τ t).1⟩
  have hk₁ : Tendsto (fun N => margin N*width s N s.k) atTop (𝓝 0) := by simpa using margin_width_tendsto s 1 s.k le_rfl
  have hk₀ : Tendsto (fun N => width s N s.k) atTop (𝓝 0) := by simpa using margin_width_tendsto s 0 s.k le_rfl
  filter_upwards [hT,Filter.eventually_all.mpr hsingle,eventually_ge_atTop 1,
    hk₁.eventually (gt_mem_nhds (by positivity : 0 < lane/200)),
    hk₀.eventually (gt_mem_nhds (by positivity : 0 < min (lane/200) (lane^2)))] with N hmargin hmic hN ht hk S D hD hW hv
  have hw : 0 < width s N s.k := rpow_pos_of_pos (by exact_mod_cast hN) _
  have hp : 1 ≤ margin N := (le_max_left ..).trans hmargin
  have h₁ : width s N s.k < lane/200 := lt_of_lt_of_le hk (min_le_left ..)
  have h₂ : width s N s.k < lane^2 := lt_of_lt_of_le hk (min_le_right ..)
  have ht' : margin N*width s N s.k < lane/200 := ht
  refine ⟨hD,hp,hl,hl',hsite,?_,?_,?_,?_,?_,?_⟩
  · intro j hj; rw [hW]; exact (hmic ⟨j,by omega⟩).1
  · intro j hj; rw [hW]; exact (hmic ⟨j,by omega⟩).2
  · rw [hW]; field_simp; linarith
  · rw [hW]; field_simp; nlinarith [mul_le_mul_of_nonneg_left h₂.le hw.le,sq_pos_of_pos hl]
  · intro j hj; rw [hv,hW]
    have hm := scaled_widths_mono s hN (Nat.zero_le j) hj.le
    have hw₀ : 0 < width s N 0 := rpow_pos_of_pos (by exact_mod_cast hN) _
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) hw₀.le]
  · rw [hW,hv,div_le_iff₀ (by positivity : 0 < (20:ℝ)*lane)]
    have hscale := (div_le_iff₀ (show 0 < 20*lane by positivity)).mp ((le_max_right (1:ℝ) (1/(20*lane))).trans hmargin)
    have hw₀ : 0 < width s N 0 := rpow_pos_of_pos (by exact_mod_cast hN) _
    nlinarith [scaled_widths_mono s hN (Nat.zero_le s.k) le_rfl,mul_le_mul_of_nonneg_left hscale hw₀.le]

end PredictiveMemory.CubicExperiment.Packing
