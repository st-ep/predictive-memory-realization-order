import PredictiveMemory.CubicPackedHandoff

/-! The arbitrary-cut estimate on the fully specified tree and kernels.
The error coefficient is fixed before the bank count and period. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped NNReal Topology
namespace PredictiveMemory.CubicExperiment.Packing
open ScoreDesign

theorem designAt_all_cuts {a : ℝ} (s : Scales a) (rootLo root c accuracy : ℝ) (hc : 0 < c)
    (small : ∀ m, ∑ j ∈ Finset.range m, SpatialBell.radius c s.β₀ j ≤ 1/4)
    {R : ℕ} (hR : 0 < R) :
    ∀ᶠ N : ℕ in atTop, ∀ (hn : 1 < (N:ℝ)) (hS : 0 < count root (margin N) (width s N) s.k),
      let D := designAt s rootLo root c accuracy R N hn hS
      ∀ T x v (t : ℝ≥0),
        |exp (-bankRate R N*t)*D.score (concat T x v) T+D.score v t-D.score (concat T x v) (T+t)| ≤
          handConstant s.k (SpatialBell.area c)*(delayCenter N*(count root (margin N) (width s N) s.k)*D.widthMass^2) := by
  have β : 1/2 ≤ s.β₀ := (le_max_right _ _).trans s.tails.1.le
  have lanes := SpatialBell.lane_tail hc β s (band:=laneBand) (by norm_num [laneBand]) 2
  have logN := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [lanes,rate_eventually hR,late_charge s,logN] with N off rat late lg hn hS
  let D := designAt s rootLo root c accuracy R N hn hS
  let S := count root (margin N) (width s N) s.k
  let B := SpatialBell.area c
  let F := stripFactor s.k ((1281:ℝ)^4) B
  let U := D.widthMass
  let M := F*U^2
  let H := delayCenter N
  have npos := zero_lt_one.trans hn
  have nn : 0 < N := by exact_mod_cast npos
  have n3 : 0 < N^3 := pow_pos nn _
  have τp : 0 < windowLength := by norm_num [windowLength]
  have tp : 1 ≤ margin N := one_le_pow₀ (show 1 ≤ log (N:ℝ) from lg)
  have ht : 0 < (N:ℝ)^(s.γ-1) := rpow_pos_of_pos npos _
  have hF : 0 ≤ F := stripFactor_nonneg _ (by norm_num)
  have hM : 0 ≤ M := mul_nonneg hF (sq_nonneg _)
  have hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1 := fun z => SpatialBell.range_value c s.β₀ (N^3) z
  have lip (p q : ℝ) : |D.bell p-D.bell q| ≤ 1*|p-q| :=
    (SpatialBell.value_lip hc s.β₀ (N^3) p q).trans (mul_le_mul_of_nonneg_right (by linarith only [small (N^3)]) (abs_nonneg _))
  have span := fun (z : ℝ) (hz : 0 ≤ z) => abs_spanKernel_le (N:=N) ht.le hz
  have dim (j : ℕ) (hj : j ≤ s.k) : (N:ℝ)^(-2:ℝ) ≤ D.width j := SpatialBell.width_lower s hn.le hj
  have w (j : ℕ) (hj : j ≤ s.k) : 1/D.width j ≤ (N:ℝ)^2 := by
    have hh := dim j hj
    rw [rpow_neg npos.le,show (2:ℝ)=(2:ℕ) by norm_num,rpow_natCast,← one_div] at hh
    exact (div_le_iff₀ (D.width_pos j hj)).mpr (by linarith only [(div_le_iff₀ (sq_pos_of_pos npos)).mp hh])
  have wv : 1/D.velocityWidth ≤ (N:ℝ)^2 := (one_div_le_one_div_of_le (D.width_pos 0 (Nat.zero_le _))
    (le_mul_of_one_le_left (D.width_pos 0 (Nat.zero_le _)).le tp)).trans (w 0 (Nat.zero_le _))
  have dly (z : ℝ) (hz : 0 ≤ z) : |D.delay z| ≤ exp (delayPrice*N-z) := by
    change |delay N z| ≤ _
    rw [abs_of_nonneg (delay_mem nn hz).1,show delayPrice*N=128*N*log (27/4) by unfold delayPrice; ring]
    exact delay_exp_bound nn hz
  have win := D.strip_mass (H:=H) (K:=(1281:ℝ)^4) (B:=B) hB (SpatialBell.integrable_value hc _ n3)
    (rpow_nonneg npos.le (-2)) (fun z l _ h => off z l h) span (by norm_num)
    (fun z hz => by
      change |delay N z| ≤ _
      rw [abs_of_nonneg (delay_mem nn hz).1]
      simpa only [H,div_eq_mul_inv,one_mul] using delay_quartic nn hz)
    (SpatialBell.integral_value hc _ n3) (fun j hj => (mul_le_of_le_one_left
      (rpow_nonneg npos.le (-2)) (by norm_num [windowLength] : windowLength ≤ 1)).trans (dim j hj))
  obtain ⟨mp,med,_⟩ := smoothing_degree_lower accuracy rat.1 rat.2.1
  have sM : 0 ≤ (S:ℝ)*M := mul_nonneg (Nat.cast_nonneg _) hM
  have sU : 0 ≤ (S:ℝ)*U^2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have H1 : 1 ≤ H := rat.2.2
  have H0 : 0 < H := zero_lt_one.trans_le H1
  have hu : H=delayUnit*N := delayCenter_eq N
  have Ueq : U=(N:ℝ)^(-widthCost s) := raw_width_mass s nn
  have ce : (⌈cutUnit*N/windowLength⌉₊:ℝ) ≤ (cutUnit/(delayUnit*windowLength)+1)*H := by
    have ceil := (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg cutUnit_pos.le npos.le) τp.le)).le
    apply ceil.trans
    have e : cutUnit*N/windowLength = cutUnit/(delayUnit*windowLength)*H := by
      rw [hu]; field_simp [delayUnit_pos.ne',τp.ne']
    rw [e,add_mul,one_mul]; linarith only [H1]
  let C := cutUnit/(delayUnit*windowLength)+1
  have payE : 2*(⌈cutUnit*N/windowLength⌉₊:ℝ)*(S*M) ≤ 2*C*H*(S*M) := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ce (by norm_num : 0 ≤ (2:ℝ))) sM).trans_eq
    dsimp only [C]; ring
  have payS := smoothing_charge rat.1 rat.2.1 med sM
  have payL : 4*(S*tailConst s.k 1 ((N:ℝ)^2))*exp (delayPrice*N-cutUnit*N/4) ≤ (S:ℝ)*U^2 := by
    rw [Ueq]
    apply (mul_le_mul_of_nonneg_left late (Nat.cast_nonneg S : 0 ≤ (S:ℝ))).trans_eq' (by ring)
  intro D₀ T x v t
  have h := D.all_cut_bound (M:=M) hM (mul_nonneg cutUnit_pos.le npos.le) rat.1 rat.2.1 mp rfl hB zero_le_one (one_le_pow₀ hn.le (n:=2))
    lip w wv span dly win T x v t
  apply h.trans
  have hS' := le_mul_of_one_le_left sM H1
  have hU' := le_mul_of_one_le_left sU H1
  have payS' := payS.trans (mul_le_mul_of_nonneg_left hS' (by positivity : 0 ≤ 4/windowLength))
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left payS' (by norm_num : 0 ≤ (3:ℝ))) payE) (payL.trans hU')).trans_eq
  dsimp only [M,F,C,handConstant,B,H,S,U]; ring

end PredictiveMemory.CubicExperiment.Packing
