import PredictiveMemory.CubicAssembly
import PredictiveMemory.StatePadding
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! From the physical tolerance at each construction index to all small absolute
tolerances. The index is chosen by the *upper bound* on the log cost. The
physical tolerances themselves need not be monotone. -/

noncomputable section
open Filter Real
open scoped Topology
namespace PredictiveMemory

/-- The physical conclusions needed at integer scales in Appendix I. Here
`p = 1 + aₖ` and the powers of log include the spatial packing loss. -/
def CubicIndexedExperiments : Prop :=
  ∀ a : ℝ, 1 ≤ a → a < 3 →
    ∃ p b A C : ℝ, a < p ∧ 0 ≤ b ∧ 0 < A ∧ 0 < C ∧
      ∀ᶠ N : ℕ in atTop, ∃ (P : Ensemble 8 1) (εN : ℝ) (r : ℕ),
        0 < εN ∧ digits εN ≤ C * N * log N ∧
        staticOrder P (εN / 64) ≤ 1 ∧ onlineOrder P εN = (r : ENat) ∧
        A * (N : ℝ)^p / (log N)^b ≤ r

private theorem adjacent_cost {p b A C a : ℝ}
    (ha : 0 ≤ a) (hp : a < p) (hA : 0 < A) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop,
      (C * ((N:ℝ)+1) * log ((N:ℝ)+1))^a ≤ A * (N:ℝ)^p / (log N)^b := by
  have hcost : 0 < (4*C)^a := rpow_pos_of_pos (by positivity) _
  have hlog := (isLittleO_log_rpow_rpow_atTop (a+b) (sub_pos.mpr hp)).bound (div_pos hA hcost)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog, eventually_ge_atTop 2] with N h hN
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < (N:ℝ) := by linarith
  have hlogpos : 0 < log (N:ℝ) := log_pos (by linarith)
  simp only [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hpos.le _),
    abs_of_nonneg (rpow_nonneg hlogpos.le _)] at h
  have hl : log ((N:ℝ)+1) ≤ 2 * log (N:ℝ) := by
    rw [show (2:ℝ) * log (N:ℝ) = log ((N:ℝ)^2) by simp [log_pow]]
    apply log_le_log (by positivity)
    nlinarith [sq_nonneg ((N:ℝ)-2)]
  have hr : C * ((N:ℝ)+1) * log ((N:ℝ)+1) ≤ (4*C*(N:ℝ)) * log N := by
    calc
      _ ≤ C * (2*(N:ℝ)) * (2*log N) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC.le) hl
          (log_nonneg (by linarith)) (by positivity)
      _ = _ := by ring
  apply (le_div_iff₀ (rpow_pos_of_pos hlogpos b)).mpr
  calc
    _ ≤ ((4*C*(N:ℝ))*log N)^a * (log N)^b := by
      apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hlogpos.le _)
      apply rpow_le_rpow _ hr ha
      exact mul_nonneg (by positivity) (log_nonneg (by linarith))
    _ = (N:ℝ)^a * ((4*C)^a * (log N)^(a+b)) := by
      rw [mul_rpow (by positivity) hlogpos.le, mul_rpow (by positivity) hpos.le, rpow_add hlogpos]; ring
    _ ≤ (N:ℝ)^a * (A * (N:ℝ)^(p-a)) := by
      apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hpos.le _)
      calc
        _ ≤ (4*C)^a * (A/(4*C)^a * (N:ℝ)^(p-a)) := mul_le_mul_of_nonneg_left h hcost.le
        _ = _ := by field_simp
    _ = A*(N:ℝ)^p := by
      rw [mul_left_comm, ← rpow_add hpos]; ring_nf

/-- Bracket a real log tolerance by two successive integer costs, with an
arbitrary minimum index. This selection needs no bound on the population size. -/
private theorem bracket (C : ℝ) (hC : 0 < C) (N₀ : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∃ N ≥ N₀,
      C*N*log N ≤ L ∧ L < C*((N:ℝ)+1)*log ((N:ℝ)+1) := by
  filter_upwards [eventually_ge_atTop (C*N₀*log N₀)] with L hL
  have hex : ∃ j : ℕ, L < C*((N₀+j:ℕ):ℝ)*log ((N₀+j:ℕ):ℝ) := by
    obtain ⟨j, hj⟩ := exists_nat_gt (max (exp 1) (max 0 (L/C)))
    have hx : exp 1 < ((N₀+j:ℕ):ℝ) := by push_cast; linarith [lt_of_le_of_lt (le_max_left _ _) hj]
    have hl : 1 ≤ log ((N₀+j:ℕ):ℝ) := by simpa using (log_le_log (exp_pos 1) hx.le)
    have hLC : L / C < (j:ℝ) := lt_of_le_of_lt ((le_max_right 0 _).trans (le_max_right _ _)) hj
    refine ⟨j, ?_⟩
    calc L < C * ((N₀+j:ℕ):ℝ) := by
           push_cast
           have hh := (div_lt_iff₀ hC).mp hLC
           nlinarith [mul_nonneg hC.le (Nat.cast_nonneg N₀)]
         _ ≤ _ := le_mul_of_one_le_right (by positivity) hl
  let j := Nat.find hex
  have hj : j ≠ 0 := by
    intro h
    have hh := Nat.find_spec hex
    change L < C*((N₀+j:ℕ):ℝ)*log ((N₀+j:ℕ):ℝ) at hh
    simp [h, not_lt_of_ge hL] at hh
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj
  have hprev := Nat.find_min hex (m := i) (show i < j by omega)
  have hnext := Nat.find_spec hex
  change L < C*((N₀+j:ℕ):ℝ)*log ((N₀+j:ℕ):ℝ) at hnext
  refine ⟨N₀+i, by omega, le_of_not_gt hprev, ?_⟩
  rw [hi, Nat.add_succ, Nat.cast_succ] at hnext
  exact hnext

theorem cubicLower_of_indexedExperiments (experiments : CubicIndexedExperiments) : CubicLower := by
  intro n hn η hη
  let a := max (3-η) 1
  have ha : 1 ≤ a := le_max_right _ _
  obtain ⟨p,b,A,C,hp,_,hA,hC,hfamily⟩ := experiments a ha (max_lt (by linarith) (by norm_num))
  have hlarge := (adjacent_cost (zero_le_one.trans ha) (b := b) hp hA hC).and hfamily
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hlarge
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp (bracket C hC N₀)
  let H := max L₀ 1
  have hH : 1 ≤ H := le_max_right _ _
  refine ⟨exp (-H), exp_pos _, exp_lt_one_iff.mpr (by linarith), ?_⟩
  intro ε hε hs
  have hlog : H < digits ε := by
    have hh := log_lt_log hε hs
    simpa [digits, one_div] using (show H < -log ε by rw [log_exp] at hh; linarith)
  obtain ⟨N, hN, hlo, hhi⟩ := hL₀ (digits ε) ((le_max_left _ _).trans hlog.le)
  obtain ⟨hadj,P, εN,r,hεN,hcost,hsP,hrP,hr⟩ := hN₀ N hN
  have hle : ε ≤ εN := by
    have hh := hcost.trans hlo
    simp only [digits, one_div, log_inv, neg_le_neg_iff] at hh
    exact (log_le_log_iff hε hεN).mp hh
  let c := ε/εN
  have hc : 0 < c := div_pos hε hεN
  have hc₁ : |c| ≤ 1 := (abs_of_pos hc).trans_le ((div_le_one hεN).mpr hle)
  obtain ⟨Q,hQ⟩ := StatePadding.exists_padded hn (P.scaleReadout c hc₁)
  have hmap (u t) : output Q u t = c * output P u t := (hQ u t).trans (output_scaleReadout ..)
  have hscale : c * εN = ε := div_mul_cancel₀ _ hεN.ne'
  have hcut := (orders_of_scaled_output hc hmap (εN/64)).1
  rw [← mul_div_assoc, hscale] at hcut
  have hon := (orders_of_scaled_output hc hmap εN).2
  rw [hscale] at hon
  refine ⟨Q,r,hcut.trans_le hsP,hon.trans hrP,?_⟩
  calc
    digits ε ^ (3-η) ≤ digits ε ^ a := rpow_le_rpow_of_exponent_le (hH.trans hlog.le) (le_max_left _ _)
    _ ≤ _ := (rpow_le_rpow (by linarith) hhi.le (zero_le_one.trans ha)).trans (hadj.trans hr)

end PredictiveMemory
