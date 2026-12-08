import PredictiveMemory.CubicDesignAtScale
import PredictiveMemory.BPhysicalPhaseRate

/-! Positive mass on actual short spans, and a global bound on leakage at
all positive lags bounded away from zero. -/
noncomputable section
open Set Real Filter
open scoped Topology
namespace PredictiveMemory.CubicExperiment.Packing

private theorem span_parameters {γ : ℝ} (hg : 0 < γ) (hg' : γ < 1) {N : ℕ} (hn : 1 ≤ (N:ℝ)) :
    let h := (N:ℝ)^(γ-1)
    0 < h ∧ h ≤ 1 ∧ (N:ℝ)*h = (N:ℝ)^γ ∧ (sqrt h)⁻¹=(N:ℝ)^((1-γ)/2) := by
  have np := zero_lt_one.trans_le hn
  refine ⟨rpow_pos_of_pos np _,rpow_le_one_of_one_le_of_nonpos hn (by linarith),?_,?_⟩
  · calc (N:ℝ)*(N:ℝ)^(γ-1) = (N:ℝ)^(1:ℝ)*(N:ℝ)^(γ-1) := by rw [rpow_one]
         _ = _ := by rw [← rpow_add np]; congr 1; ring
  · rw [sqrt_eq_rpow,← rpow_mul np.le,← rpow_neg np.le]; congr 1; ring

theorem span_core_eventually {γ C : ℝ} (hg : 0 < γ) (hg' : γ < 1) (hc : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∀ z : ℝ, 0 ≤ z → z ≤ C*margin N/N →
      exp (-7) ≤ spanKernel N ((N:ℝ)^(γ-1)) z := by
  have h := BPhysical.PhaseWindow.pay (a:=0) (b:=1/2) (by norm_num) hc (by norm_num : (0:ℝ)<1/2) 4
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop 1] with N hN n1 z z0 zc
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast n1
  have hp := zero_lt_one.trans_le hn
  obtain ⟨h0,h1,hnγ,invh⟩ := span_parameters hg hg' hn
  let h := (N:ℝ)^(γ-1)
  have hN' : C*margin N ≤ (1/2)*(N:ℝ)^(1/2:ℝ) := by simpa [margin] using hN
  have zz : z ≤ 1/2*(N:ℝ)^(-(1/2):ℝ) := by
    apply zc.trans
    apply (div_le_div_of_nonneg_right hN' hp.le).trans_eq
    rw [mul_div_assoc,← rpow_sub_one hp.ne']; congr 2; ring
  have z1 := zz.trans (mul_le_of_le_one_right (by norm_num) (rpow_le_one_of_one_le_of_nonpos hn (by norm_num)))
  have z2 : z/sqrt h ≤ 1/2 := by
    rw [div_eq_mul_inv,invh]
    apply (mul_le_mul zz (rpow_le_rpow_of_exponent_le hn (show (1-γ)/2 ≤ 1/2 by linarith)) (by positivity) (by positivity)).trans_eq
    rw [mul_assoc,← rpow_add hp,neg_add_cancel,rpow_zero,mul_one]
  have zs : z ≤ N*h/2 := z1.trans (by rw [hnγ]; linarith only [one_le_rpow hn hg.le])
  have z₆ : 6*z/sqrt h ≤ 3 := by rw [mul_div_assoc]; linarith only [z2]
  apply (exp_le_exp.mpr (by linarith only [z1,z₆] : -7 ≤ -z-6*z/sqrt h)).trans
    (span_short (by omega : 0 < N) h0 h1 z0 zs).1

theorem span_tail_eventually {γ b : ℝ} (hg : 0 < γ) (hg' : γ < 1) (hb : 0 < b) (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ z : ℝ, b ≤ z → |spanKernel N ((N:ℝ)^(γ-1)) z| ≤
      (N:ℝ)^(-A)*exp (-z) := by
  let α := (1-γ)/2
  have hα : 0 < α := by dsimp [α]; linarith
  have h := BPhysical.PhaseWindow.pay (a:=0) (b:=α) hα (C:=|A|+log 2) (by positivity [log_pos (by norm_num : (1:ℝ)<2)])
    (half_pos hb) 1
  have hgrows := (tendsto_rpow_atTop hg).comp tendsto_natCast_atTop_atTop
  have lg := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,hgrows.eventually_ge_atTop (2*b),lg.eventually_ge_atTop 1,eventually_ge_atTop 1] with N p q lg n1 z hz
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast n1
  have hp := zero_lt_one.trans_le hn
  let H := (N:ℝ)^(γ-1)
  obtain ⟨h0,h1,hnγ,invh⟩ := span_parameters hg hg' hn
  have sr : 0 < sqrt H := sqrt_pos.mpr h0
  have bl : b ≤ N*H/2 := by rw [hnγ]; linarith only [show 2*b ≤ (N:ℝ)^γ from q]
  have floor : log 2+A*log (N:ℝ) ≤ b/(2*sqrt H) := by
    have p' : (|A|+log 2)*log (N:ℝ) ≤ b/2*(N:ℝ)^α := by simpa using p
    rw [show b/(2*sqrt H)=b/2*(sqrt H)⁻¹ by ring,invh]
    have h1 := le_mul_of_one_le_right (log_nonneg (by norm_num : (1:ℝ)≤2)) (show 1 ≤ log (N:ℝ) from lg)
    nlinarith only [p',h1,mul_le_mul_of_nonneg_right (le_abs_self A) (log_nonneg hn)]
  have all : |spanKernel N H z| ≤ 2*exp (-z-b/(2*sqrt H)) := by
    by_cases short : z ≤ N*H
    · obtain ⟨pos,up⟩ := span_intermediate (by omega : 0 < N) h0 h1 hb.le bl hz short
      rw [abs_of_pos pos]; exact up
    · apply (span_long (by omega : 0 < N) h0 h1 (le_of_lt (lt_of_not_ge short))).trans
      apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
      have bound : b/(2*sqrt H) ≤ N*sqrt H/4 := by
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith only [bl,congrArg (fun x => (N:ℝ)*x) (sq_sqrt h0.le)]
      linarith
  apply all.trans
  rw [rpow_def_of_pos hp,← exp_add]
  calc _ = exp (log 2 + (-z-b/(2*sqrt H))) := by rw [exp_add,exp_log (by norm_num : 0 < (2:ℝ))]
       _ ≤ _ := exp_le_exp.mpr (by linarith only [floor])

theorem smoothing_core_eventually (accuracy : ℝ) {R : ℕ} (hR : 0 < R) :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ Icc (0:ℝ) (4*R*delayCenter N),
      1/4 ≤ smoothing (bankRate R N) (smoothingDegree accuracy R N) z := by
  filter_upwards [rate_eventually hR] with N ha z hz
  let a := bankRate R N
  let m := smoothingDegree accuracy R N
  have aH : 4*R*delayCenter N=1/(4*a) := by
    dsimp only [a,bankRate]; field_simp [show (R:ℝ) ≠ 0 by exact_mod_cast hR.ne',show delayCenter N ≠ 0 by linarith only [ha.2.2]]; ring
  obtain ⟨hm,_,hwin⟩ := smoothing_degree_lower accuracy ha.1 ha.2.1
  have ht := hz.2.trans (aH.le.trans hwin)
  have h := smoothing_early hm ⟨ha.1.le,ha.2.1⟩ ⟨hz.1,ht⟩
  have e : a*z ≤ 1/4 := by
    have hh := mul_le_mul_of_nonneg_left (hz.2.trans aH.le) ha.1.le
    change a*z ≤ a*(1/(4*a)) at hh
    apply hh.trans_eq; field_simp [show a ≠ 0 from ha.1.ne']
  have h2 : (1/2:ℝ)^m ≤ 1/2 := by simpa using pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) hm
  have lo := add_one_le_exp (-(a*z))
  rw [neg_mul] at h
  linarith only [(abs_le.mp h).2,h2,lo,e]

end PredictiveMemory.CubicExperiment.Packing
