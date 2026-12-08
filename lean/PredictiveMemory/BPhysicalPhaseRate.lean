import PredictiveMemory.BPhysicalPhaseApprox
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Choosing the short-interval phase approximant at the powers in Appendix I.
All bandwidths and degrees are chosen before the individual frequency. -/

noncomputable section
open Real Filter Polynomial
set_option maxHeartbeats 1400000
namespace PredictiveMemory.BPhysical.PhaseWindow

theorem pay {a b C D : ℝ} (hab : a < b) (hC : 0 < C) (hD : 0 < D) (p : ℕ) :
    ∀ᶠ N : ℝ in atTop, C*(log N)^p*N^a ≤ D*N^b := by
  have h := (isLittleO_log_rpow_rpow_atTop (p:ℝ) (sub_pos.mpr hab)).def (div_pos hD hC)
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with N hn hN
  have h0 : 0 < N := zero_lt_one.trans hN
  change ‖(log N)^(p:ℝ)‖ ≤ (D/C)*‖N^(b-a)‖ at hn
  rw [Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg (log_nonneg hN.le) _),
    Real.norm_of_nonneg (rpow_nonneg h0.le _)] at hn
  calc
    _ ≤ C*((D/C)*N^(b-a))*N^a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hC.le) (rpow_nonneg h0.le _)
    _ = D*(N^(b-a)*N^a) := by field_simp
    _ = D*N^b := by rw [← rpow_add h0,sub_add_cancel]

private theorem sqrt_scale {S N : ℝ} (hS : 0 < S) (hN : 0 < N) (b : ℝ) :
    sqrt (4*N^b/S) = sqrt (4/S) * N^(b/2) := by
  rw [show 4*N^b/S = (4/S)*(N^b) by ring,Real.sqrt_mul (by positivity),Real.sqrt_eq_rpow,
    show sqrt (N^b) = N^(b/2) by rw [sqrt_eq_rpow,← rpow_mul hN.le]; congr 1; ring]

private theorem ceil_scales {N : ℝ} (hN : 1 ≤ N) {e : ℝ} (he : 0 ≤ e) :
    1 ≤ ⌈N^e⌉₊ ∧ N^e ≤ (⌈N^e⌉₊:ℝ) ∧ (⌈N^e⌉₊:ℝ) ≤ 2*N^e := by
  have hn := Real.one_le_rpow hN he
  refine ⟨Nat.one_le_ceil_iff.mpr (zero_lt_one.trans_le hn),Nat.le_ceil _,?_⟩
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans hn)]

private theorem inverse_pow (b : ℝ) (hb : 0 < b) (j : ℕ) :
    (1/b)^j = exp (-(j:ℝ)*log b) := by
  rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log hb,one_div,inv_pow]

/-- For frequencies up to `C N^a`, every phase is realized with the same
degree cap. The aperture is `C (log N)^8 N^-b`, where `a>b>0`.
The error is an arbitrary prescribed inverse power of `N`. -/
theorem eventually_phase {a b ρ S C A : ℝ} (hb : 0 < b) (ha : b < a) (hρ : 0 < ρ)
    (hS : 0 < S) (hC : 0 < C) (hA : 0 < A) :
    ∀ᶠ N : ℝ in atTop, ∀ ω : ℝ, |ω| ≤ C*N^a →
      ∃ P : ℂ[X], (P.natDegree:ℝ) ≤ N^(a-b/2+ρ) ∧
        (∀ x ∈ Set.Icc (0:ℝ) S, ‖P.eval (x:ℂ)‖ ≤ 2) ∧
        ∀ x ∈ Set.Icc (0:ℝ) (C*(log N)^8*N^(-b)), ‖P.eval (x:ℂ)-Complex.exp (Complex.I*ω*x)‖ ≤ N^(-A) := by
  let t := min b ρ / 16
  have ht : 0 < t := div_pos (lt_min hb hρ) (by norm_num)
  have htb : 16*t ≤ b := by dsimp [t]; linarith [min_le_left b ρ]
  have htρ : 16*t ≤ ρ := by dsimp [t]; linarith [min_le_right b ρ]
  let g := b/2-t
  let e := a-b+4*t
  let f := a-b+5*t
  have hg : 0 < g := by dsimp [g]; linarith
  have he : 0 < e := by dsimp [e]; linarith
  have hf : e < f := by dsimp [e,f]; linarith
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hlog4 : 0 < log 4 := log_pos (by norm_num)
  have hsqrt : 0 < sqrt (4/S) := by positivity
  have hc1 := pay (a:=-b) (b:=-b+t) (by linarith) hC zero_lt_one 8
  have hc2 := pay (a:=-b+t) (b:=0) (by linarith) zero_lt_one hS 0
  have hc3 := pay (a:= -(t/2)) (b:=0) (by linarith) (mul_pos (by norm_num : (0:ℝ)<2) hsqrt)
    (by norm_num : (0:ℝ)<1/32) 0
  have hc4 := pay (a:=0) (b:=t/2) (by linarith) (by norm_num : (0:ℝ)<8) hsqrt 0
  have hc5 := pay (a:=a-b+3*t) (b:=e) (by dsimp [e]; linarith)
    (mul_pos (by norm_num : (0:ℝ)<2) hC) (half_pos hlog2) 0
  have hc6 := pay (a:=0) (b:=e) he (add_pos hA hlog2) (half_pos hlog2) 1
  have hc7 := pay (a:=e) (b:=f) hf (show 0 < 2*(a+2) by linarith) hlog4 1
  have hc8 := pay (a:=0) (b:=f) (he.trans hf) (add_pos hA hlog2) hlog4 1
  have hc9 := pay (a:=f+g) (b:=a-b/2+ρ) (by dsimp [f,g]; linarith)
    (by norm_num : (0:ℝ)<22) zero_lt_one 0
  filter_upwards [hc1,hc2,hc3,hc4,hc5,hc6,hc7,hc8,hc9,eventually_ge_atTop (exp 1),eventually_ge_atTop (1+C*S)] with
    N h1 h2 h3 h4 h5 h6 h7 h8 h9 hNexp hNC
  simp only [pow_zero,rpow_zero,one_mul,mul_one,pow_one] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hL : 1 ≤ log N := by
    have hz := (exp_pos 1).trans_le hNexp
    rwa [← exp_le_exp,exp_log hz]
  have hN : 1 ≤ N := (one_le_exp zero_le_one).trans hNexp
  have hNp := zero_lt_one.trans_le hN
  let m := ⌈N^g⌉₊
  let s := ⌈N^e⌉₊
  let j := ⌈N^f⌉₊
  obtain ⟨hm,hmₗ,hmᵤ⟩ := ceil_scales hN hg.le
  obtain ⟨hs,hsₗ,hsᵤ⟩ := ceil_scales hN he.le
  obtain ⟨hj,hjₗ,hjᵤ⟩ := ceil_scales hN (he.trans hf).le
  change 1 ≤ m at hm
  change N^g ≤ (m:ℝ) at hmₗ
  change (m:ℝ) ≤ 2*N^g at hmᵤ
  change N^e ≤ (s:ℝ) at hsₗ
  change (s:ℝ) ≤ 2*N^e at hsᵤ
  change N^f ≤ (j:ℝ) at hjₗ
  change (j:ℝ) ≤ 2*N^f at hjᵤ
  intro ω hω
  have Rpos : 0 < N^(-b+3*t) := rpow_pos_of_pos hNp _
  have hnear : (m:ℝ)*sqrt (4*N^(-b+t)/S) ≤ 1/32 := by
    rw [sqrt_scale hS hNp]
    apply (mul_le_mul_of_nonneg_right hmᵤ (by positivity)).trans
    convert h3 using 1
    rw [show 2*N^g*(sqrt (4/S)*N^((-b+t)/2)) = 2*sqrt (4/S)*(N^g*N^((-b+t)/2)) by ring,
      ← rpow_add hNp]
    congr 2; dsimp [g]; ring
  have hfar : 8 ≤ (m:ℝ)*sqrt (4*N^(-b+3*t)/S) := by
    rw [sqrt_scale hS hNp]
    apply h4.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hmₗ (by positivity))
    rw [show N^g*(sqrt (4/S)*N^((-b+3*t)/2)) = sqrt (4/S)*(N^g*N^((-b+3*t)/2)) by ring,← rpow_add hNp]
    apply le_of_eq
    congr 2; dsimp [g]; ring
  have heta : N^(-A)/2 ≤ 1 := by
    have h := rpow_le_one_of_one_le_of_nonpos hN (by linarith : -A ≤ 0)
    linarith
  have herrExp : N^(-A)/2 = exp (-(A*log N+log 2)) := by
    rw [Real.exp_neg,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2),Real.rpow_def_of_pos hNp]
    rw [mul_neg,mul_comm (log N) A,Real.exp_neg]
    ring
  have hlocal : (1/2:ℝ)^s * exp (2*|ω| * N^(-b+3*t)) ≤ N^(-A)/2 := by
    rw [inverse_pow _ (by norm_num) s,herrExp,← exp_add,exp_le_exp]
    have hW := mul_le_mul_of_nonneg_right hω Rpos.le
    rw [mul_assoc,← rpow_add hNp,show a+(-b+3*t)=a-b+3*t by ring] at hW
    nlinarith [mul_le_mul_of_nonneg_right hsₗ hlog2.le,mul_le_mul_of_nonneg_left hL hlog2.le]
  have hjsmall : (1/4:ℝ)^j ≤ N^(-A)/2 := by
    rw [inverse_pow _ (by norm_num) j,herrExp,exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_right hjₗ hlog4.le,mul_le_mul_of_nonneg_left hL hlog2.le]
  have hglobal : (1/4:ℝ)^j * (s*(1+|ω| * S)^s) ≤ 1 := by
    have hbase : 1+|ω| * S ≤ N^(a+1) := by
      rw [rpow_add hNp,rpow_one]
      have hNa := one_le_rpow hN (hb.trans ha).le
      nlinarith [mul_le_mul_of_nonneg_left hNC (rpow_nonneg hNp.le a),mul_le_mul_of_nonneg_right hω hS.le]
    have hS' : (s:ℝ) ≤ exp s := by linarith [add_one_le_exp (s:ℝ)]
    calc
      _ ≤ (1/4:ℝ)^j * (exp s*(N^(a+1))^s) := by gcongr
      _ = exp (-(j:ℝ)*log 4 + s + s*((a+1)*log N)) := by
        rw [inverse_pow _ (by norm_num) j,rpow_def_of_pos hNp,← exp_nat_mul,← exp_add,← exp_add]
        congr 1; ring
      _ ≤ 1 := by
        apply exp_le_one_iff.mpr
        have hbig : 1+(a+1)*log N ≤ (a+2)*log N := by linarith
        have hapos : 0 ≤ a := (hb.trans ha).le
        have hlogN : 0 ≤ log N := (log_nonneg hN)
        have hcmp := mul_le_mul hsᵤ hbig (show 0 ≤ 1+(a+1)*log N by positivity) (by positivity)
        nlinarith [mul_le_mul_of_nonneg_right hjₗ hlog4.le]
  obtain ⟨hun,hloc⟩ := phase_bounds hm hS
    (rpow_le_rpow_of_exponent_le hN (by linarith : -b+t ≤ -b+3*t)) h2 hnear hfar heta hlocal hglobal
  refine ⟨phase m j s ω S,?_,hun,?_⟩
  · apply (Nat.cast_le.mpr (phase_degree m j s ω S)).trans
    push_cast
    have hJ := Real.one_le_rpow hN (he.trans hf).le
    have hdeg : N^e ≤ N^(f+g) := rpow_le_rpow_of_exponent_le hN (by linarith)
    have hA' := mul_le_mul (by linarith : 2*(j:ℝ)+1 ≤ 5*N^f)
      (by linarith : 2*(m:ℝ) ≤ 4*N^g) (by positivity) (by positivity)
    rw [show 5*N^f*(4*N^g)=20*(N^f*N^g) by ring,← rpow_add hNp] at hA'
    linarith
  · intro x hx
    have h := hloc x ⟨hx.1,hx.2.trans h1⟩
    linarith

end PredictiveMemory.BPhysical.PhaseWindow
