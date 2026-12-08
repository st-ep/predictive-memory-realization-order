import PredictiveMemory.CubicBellTail
import PredictiveMemory.BExperimentBankScales

/-! Uniform inverse-power leakage beyond the fixed-clock plateaus. A cubic
truncation in N suffices for all spatial arguments up to order N² and for
the global real bound used by the handoff. -/
noncomputable section
open Set Real Filter
open scoped Topology
namespace PredictiveMemory.CubicExperiment.SpatialBell

theorem scaled_tail {c β d : ℝ} (hc : 0 < c) (hb : 1/2 ≤ β) (hd : 0 < d) (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, d*Packing.margin N ≤ |x| →
      value c β (N^3) x ≤ (N:ℝ)^(-A) := by
  let R := (|A|+1)/log 4+2
  have l4 : 0 < log 4 := log_pos (by norm_num)
  have rp : 0 < R := by unfold R; positivity
  let h := sqrt (c*d/2)
  have hpos : 0 < h := sqrt_pos.mpr (by positivity)
  have lg := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [lg.eventually_ge_atTop (max 1 (R/h)), eventually_ge_atTop ⌈R+1⌉₊,
    eventually_ge_atTop 2] with N hL hN hN₂ x hx
  have nn : (2:ℝ) ≤ N := by exact_mod_cast hN₂
  have npos : 0 < (N:ℝ) := by linarith
  let L := log (N:ℝ)
  have lp : 1 ≤ L := (le_max_left ..).trans hL
  have hr : R ≤ h*L := by
    rw [mul_comm]
    exact (div_le_iff₀ hpos).mp ((le_max_right ..).trans hL)
  have ln : L ≤ (N:ℝ) := (Real.log_le_sub_one_of_pos npos).trans (by linarith)
  have rn : R ≤ (N:ℝ) := by linarith only [(Nat.le_ceil (R+1)).trans (Nat.cast_le.mpr hN)]
  have scaled : R*L ≤ h*L^2 := by
    exact (mul_le_mul_of_nonneg_right hr (by linarith : 0 ≤ L)).trans_eq (by ring)
  have hz : 0 ≤ d*Packing.margin N := by unfold Packing.margin; positivity
  let v := c*(d*Packing.margin N)/2
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have ident : (h*L^2)^2=v := by
    dsimp [v,Packing.margin,L,h]
    rw [mul_pow,Real.sq_sqrt (by positivity)]; ring
  have oneR : 1 ≤ R := by dsimp [R]; linarith only [div_nonneg (by positivity : 0 ≤ |A|+1) l4.le]
  have oneb : 1 ≤ h*L^2 := (one_le_mul_of_one_le_of_one_le oneR lp).trans scaled
  have onev : 1 ≤ v := by rw [← ident]; exact one_le_pow₀ oneb
  have root : h*L^2=v^(1/2:ℝ) := by rw [← sqrt_eq_rpow,← ident,sqrt_sq (by linarith)]
  have bound : R*L ≤ min ((N^3:ℕ):ℝ) (v^β) := by
    refine le_min ?_ (scaled.trans (root.le.trans (rpow_le_rpow_of_exponent_le onev hb)))
    push_cast
    exact (mul_le_mul rn ln (by linarith) npos.le).trans (by
      rw [pow_succ _ 2,pow_two]; exact le_mul_of_one_le_right (by positivity) (by linarith))
  have b := tail_uniform hc (by linarith : 0 < β) (N^3) hz hx
  rw [rpow_def_of_pos npos] 
  apply b.trans (exp_le_exp.mpr ?_)
  change log 4-log 4*min _ (v^β) ≤ _
  have n := mul_le_mul_of_nonneg_left bound l4.le
  have ri : log 4 *R=|A|+1+2*log 4 := by dsimp only [R]; field_simp
  have pay : log 4 ≤ log 4*L := le_mul_of_one_le_right l4.le lp
  have absA := mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith : 0 ≤ L)
  rw [← mul_assoc,ri] at n
  change _ ≤ L*(-A)
  nlinarith only [n,absA,pay,l4.le,lp]

/-- The growing cutoff contains every inverse width in the finite tree. -/
theorem width_exponents_lt_two {a : ℝ} (s : Scales a) (j : ℕ) (hj : j ≤ s.k) :
    1 ≤ s.widthExponent j ∧ s.widthExponent j < 2 := by
  induction j with
  | zero => rw [s.first_width]; norm_num
  | succ j ih =>
    have h := s.widths j (by omega)
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    exact ⟨h₁.trans h.1.le,by linarith only [h.2,s.span.2.2.2.2.2,h₂]⟩

theorem width_lower {a : ℝ} (s : Scales a) {N : ℕ} (hn : 1 ≤ (N:ℝ)) {j : ℕ} (hj : j ≤ s.k) :
    (N:ℝ)^(-2:ℝ) ≤ Packing.width s N j :=
  rpow_le_rpow_of_exponent_le hn (neg_le_neg (width_exponents_lt_two s j hj).2.le)

theorem lane_tail {c β : ℝ} (hc : 0 < c) (hb : 1/2 ≤ β) {a : ℝ} (s : Scales a) {band : ℝ} (hbnd : 0 < band) (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ z lane : ℝ, band < |z-lane| →
      value c β (N^3) ((z-lane)/(Packing.margin N*Packing.width s N 0)) ≤ (N:ℝ)^(-A) := by
  have hh := (isLittleO_log_rpow_rpow_atTop 8 (by norm_num : (0:ℝ) < 1)).bound hbnd
  filter_upwards [scaled_tail hc hb (d:=1) zero_lt_one A, tendsto_natCast_atTop_atTop.eventually hh,eventually_ge_atTop 2] with N tail h N₂ z lane hz
  have nn : (2:ℝ) ≤ N := by exact_mod_cast N₂
  have npos : 0 < (N:ℝ) := by linarith
  have lp := log_pos (show (1:ℝ)<N by linarith)
  have tp : 0 < Packing.margin N := pow_pos lp _
  simp only [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg lp.le _),rpow_one,abs_of_nonneg npos.le] at h
  rw [show (8:ℝ)=(8:ℕ) by norm_num, Real.rpow_natCast] at h
  apply tail
  rw [one_mul,abs_div,Packing.width,s.first_width,rpow_neg npos.le,rpow_one,
    abs_of_pos (mul_pos tp (inv_pos.mpr npos)),le_div_iff₀ (mul_pos tp (inv_pos.mpr npos))]
  rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ npos]
  apply le_trans _ (mul_le_mul_of_nonneg_right hz.le npos.le)
  simpa only [Packing.margin,← pow_add,show (4+4:ℕ)=8 by decide] using h

end PredictiveMemory.CubicExperiment.SpatialBell
