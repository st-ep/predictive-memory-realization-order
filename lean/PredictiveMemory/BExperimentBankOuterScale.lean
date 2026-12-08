import PredictiveMemory.BExperimentBankOuter
import PredictiveMemory.BExperimentBankAdmissible

/-! At every sufficiently large scale, all physical perturbations stay in
their own expanded bands and change the velocity by less than the lane gap. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace PredictiveMemory.CubicExperiment.Packing
open Calendar PreparedPath

theorem outer_settings_eventually {a lo root lane : ℝ} (s : Scales a) (hl : 0 < lane) (hl' : lane ≤ 1/20)
    (hsite : Icc lo (lo+root) ⊆ Ioo (-lane) lane) :
    ∀ᶠ N : ℕ in atTop, ∀ {S : ℕ} (D : ScoreDesign s.k S),
      PatchGeometry D (margin N) lo root → D.width=width s N →
      D.velocityWidth=margin N*width s N 0 → OuterSettings D (margin N) lo root lane := by
  have basic := lane_settings_eventually s hl hl' hsite
  have hlog := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  have single (jj : Fin (s.k+1)) : ∀ᶠ N in atTop,
      ∀ τ t, |(markerPulse lane τ (margin N*width s N jj/lane)).speed t| ≤ 1/1000 := by
    have hj : jj.val ≤ s.k := by omega
    have hlim : Tendsto (fun N => margin N*width s N jj.val/lane) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using (margin_width_tendsto s 1 jj hj).div_const lane
      · filter_upwards [hlog,eventually_ge_atTop 1] with N hm hN
        exact div_pos (mul_pos (pow_pos (zero_lt_one.trans_le hm) 4) (rpow_pos_of_pos (by exact_mod_cast hN) _)) hl
    have hsmall := (margin_width_tendsto s 1 jj hj).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/50000))
    filter_upwards [hlim.eventually (marker_shift_envelope hl),hsmall] with N hb hN τ t
    apply (hb τ t).2.trans
    change margin N^1*width s N jj < 1/50000 at hN
    rw [pow_one] at hN
    calc _ = (45/2:ℝ)*(margin N*width s N jj) := by field_simp; ring
         _ ≤ _ := by linarith
  have hterminal := (margin_width_tendsto s 1 s.k le_rfl).eventually (gt_mem_nhds (by positivity : 0 < lane/10000))
  have hshift := (margin_width_tendsto s 2 s.k le_rfl).eventually (gt_mem_nhds (by positivity : 0 < lane^2/20))
  filter_upwards [basic,Filter.eventually_all.mpr single,hterminal,hshift,eventually_ge_atTop 1] with N base hmarks hterm hsmall hn S D hD hW hvel
  let w := width s N s.k
  let T := margin N
  have h := base D hD hW hvel
  have hw : 0 < w := rpow_pos_of_pos (by exact_mod_cast hn) _
  have hT : 1 ≤ T := h.margin
  have hh : 0 < w/(2*lane) := div_pos hw (by positivity)
  let hlen := w/(2*lane)
  let d := (7/4:ℝ)*T*hlen
  have hd : 0 ≤ d := by dsimp [d,hlen]; positivity [show 0 ≤ T by linarith]
  have hsmall' : T^2*w < lane^2/20 := hsmall
  have hterm' : T*w < lane/10000 := by simpa only [pow_one] using hterm
  have hs : 0 ≤ 2*d+hlen := by dsimp only [hlen]; positivity
  have ha : 2*d+hlen ≤ (9/2)*T*hlen := by dsimp [d]; nlinarith [mul_nonneg (sub_nonneg.mpr hT) hh.le]
  have upper : (1/5:ℝ)*(2*d+hlen)^2 ≤ w/8 := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs ha 2) (by norm_num : (0:ℝ) ≤ 1/5)).trans
    dsimp only [hlen]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hsmall'.le hw.le, mul_nonneg (sq_nonneg T) (sq_nonneg w)]
  have upperV : (1/5:ℝ)*(2*d+hlen) ≤ 1/1000 := by
    apply (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 1/5)).trans
    dsimp only [hlen]; field_simp; linarith
  constructor
  · exact h
  · rintro (m|l) t
    · obtain ⟨l,j,hm⟩ := marker_witness D m
      change |(markerPulse lane _ _).displacement t| ≤ D.width m.val.1/8
      rw [hm]; exact h.marker_displacement j j.isLt _ _
    · change |(leafPath lane T (D.width s.k) (D.daughter l s.k)).displacement t| ≤ D.width s.k/8
      rw [hW]; exact (leaf_shift_envelope hh.le hd (by norm_num : |(1/10:ℝ)| ≤ 1/10)).1.trans upper
  · rintro (m|l) t
    · obtain ⟨l,j,hm⟩ := marker_witness D m
      change |(markerPulse lane _ _).speed t| ≤ _
      rw [hm,hW]; exact hmarks ⟨j.val,by omega⟩ _ _
    · change |(leafPath lane T (D.width s.k) (D.daughter l s.k)).speed t| ≤ 1/1000
      rw [hW]; exact (leaf_shift_envelope hh.le hd (by norm_num : |(1/10:ℝ)| ≤ 1/10)).2.trans upperV

end PredictiveMemory.CubicExperiment.Packing
