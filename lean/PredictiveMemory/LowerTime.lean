import PredictiveMemory.LowerNeighborhood

noncomputable section
open Real Filter
namespace PredictiveMemory.LowerFamily
open LowerPulse

/-- The factor in front of the logarithm is M, even when B bounds the
squared Euclidean length of an entire joint writing column. -/
theorem budget_le {M : ℕ} (hM : 0<M) {level B U V W : ℝ} (hl : 0 < level) (hB : 0≤B)
    (hU : (M:ℝ) ≤ exp U) (hV : B ≤ exp V) (hW : level⁻¹ ≤ exp W)
    (hVW : 0≤V+W) :
    (testBudget M level B:ℝ) ≤ (M:ℝ)*(2*(U+V+W+4)+1) := by
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have h1 : (1:ℝ) ≤ exp (V+W) := one_le_exp hVW
  have hbw : B/level ≤ exp (V+W) := by
    rw [div_eq_mul_inv,exp_add]
    exact mul_le_mul hV hW (inv_pos.mpr hl).le (exp_pos _).le
  have harg : (M:ℝ)*(1+B/level) ≤ exp (U+V+W+2) := by
    calc _ ≤ exp U*(exp 2 * exp (V+W)) := by
           apply mul_le_mul hU _ (by positivity) (exp_pos _).le
           nlinarith [add_one_le_exp 2,mul_le_mul_of_nonneg_right (add_one_le_exp 2) (exp_pos (V+W)).le]
         _ = _ := by rw [← exp_add,← exp_add]; congr 1; ring
  have harg1 : 1 ≤ (M:ℝ)*(1+B/level) := one_le_mul_of_one_le_of_one_le hM' (by linarith [div_nonneg hB hl.le])
  have hlog := Real.log_le_log (zero_lt_one.trans_le harg1) harg
  rw [log_exp] at hlog
  unfold testBudget
  push_cast
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ 2*(log ((M:ℝ)*(1+B/level))+2) by linarith [log_nonneg harg1])
  linarith

theorem index_tendsto (n : ℕ) : Tendsto (fun k : ℕ => (indexDim n k:ℝ)) atTop atTop := by
  let a := (4*((n:ℝ)+1))
  have ha : 0<a := by dsimp [a]; positivity
  apply tendsto_atTop_mono' atTop _ ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_div_const ha)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
  apply (div_le_iff₀ ha).2
  rw [mul_comm]
  dsimp [a]
  exact_mod_cast k_le_index n k hk

theorem polynomial_le_exp (n p : ℕ) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, C*(indexDim n k:ℝ)^p ≤ exp (indexDim n k:ℝ) := by
  have ht := (tendsto_pow_mul_exp_neg_atTop_nhds_zero p).comp (index_tendsto n)
  have h := (ht.const_mul C).eventually (eventually_le_nhds (show C*0 < 1 by simp))
  filter_upwards [h] with k hk
  change C*(_*exp (-(indexDim n k:ℝ))) ≤ 1 at hk
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_one (exp_pos _)] at hk
  exact hk

/-- The test budget permits every requested short continuation and its
reserved interval while retaining exponential proximity to the origin.
The choice of K depends on the target neighborhood, and precedes the
constant in κ. -/
theorem schedule_time (n : ℕ) {c K C D₀ B₀ : ℝ} (hK : c+5 ≤ K)
    (hC : 0<C) (hD : 0≤D₀) (hB : 0≤B₀) :
    ∀ᶠ k : ℕ in atTop, let d := indexDim n k
      let M := N n k + n
      let κ := exp (-(C*(d:ℝ)^2*k))
      let h := exp (-(K*d))
      (testBudget M (κ^2/16) (B₀*M):ℝ) * ((D₀*d*k+1)*h) ≤ exp (-(c*d)) := by
  let a := (4*((n:ℝ)+1))
  have ha : 0<a := by dsimp [a]; positivity
  let b := (n:ℝ)+1
  let v := B₀*b+1
  have hb : 0<b := by dsimp [b]; positivity
  have hv : 0<v := by dsimp [v]; positivity
  let F := 2*(b+v+2+2*C*a+20)+1
  filter_upwards [eventually_ge_atTop (1:ℕ),(index_tendsto n).eventually_ge_atTop b,
    polynomial_le_exp n 3 F, polynomial_le_exp n 2 (D₀*a+1)] with k hk hdb hpoly hslots
  let d := indexDim n k
  let M := N n k+n
  let κ := exp (-(C*(d:ℝ)^2*k))
  have hκ : 0<κ := exp_pos _
  have hd : 1≤(d:ℝ) := by exact_mod_cast index_pos n k hk
  have hd0 : 0≤(d:ℝ) := Nat.cast_nonneg _
  have hk' : (k:ℝ)≤a*d := by dsimp [a,d]; exact_mod_cast k_le_index n k hk
  have hN : (N n k:ℝ) = (2:ℝ)^d := by exact_mod_cast sign_count (Index n k)
  have h2 : (2:ℝ)^d ≤ exp (d:ℝ) := by
    rw [← mul_one (d:ℝ),exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
  have hE := one_le_exp hd0
  have hm : (M:ℝ) ≤ b*exp d := by
    simp only [M,Nat.cast_add,hN,b]; nlinarith [mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg (α:=ℝ) n)]
  have hu : (M:ℝ) ≤ exp (b+d) := by
    rw [exp_add]; exact hm.trans (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp b]) (exp_pos _).le)
  have hv' : B₀*(M:ℝ) ≤ exp (v+d) := by
    rw [exp_add]
    apply (mul_le_mul_of_nonneg_left hm hB).trans
    rw [← mul_assoc]; apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    have : B₀*b+1=v := rfl
    linarith [add_one_le_exp v]
  have hw : (κ^2/16)⁻¹ ≤ exp (16+2*C*(d:ℝ)^2*k) := by
    dsimp [κ]
    rw [← exp_nat_mul,inv_div,div_eq_mul_inv,← exp_neg,exp_add]
    norm_num
    convert mul_le_mul_of_nonneg_right (show (16:ℝ) ≤ exp 16 by linarith [add_one_le_exp 16]) (exp_pos (2*C*(d:ℝ)^2*k)).le using 2; ring_nf
  have hM : 0<M := by have : 0<N n k := Fintype.card_pos; dsimp [M]; omega
  have hj := budget_le hM (by positivity : 0<κ^2/16) (mul_nonneg hB (Nat.cast_nonneg (α:=ℝ) M))
    hu hv' hw (by positivity)
  have hd2 : 1≤(d:ℝ)^2 := one_le_pow₀ hd
  have hd3 : 1≤(d:ℝ)^3 := one_le_pow₀ hd
  have hdle : (d:ℝ)≤(d:ℝ)^3 := by nlinarith [mul_le_mul_of_nonneg_right hd2 hd0]
  have hsize : 2*(b+d+(v+d)+(16+2*C*(d:ℝ)^2*k)+4)+1 ≤ F*(d:ℝ)^3 := by
    dsimp [F]
    nlinarith only [mul_le_mul_of_nonneg_left hk' (show 0≤2*C*(d:ℝ)^2 by positivity),
      mul_le_mul_of_nonneg_left hd3 hb.le,mul_le_mul_of_nonneg_left hd3 hv.le,hd3,hdle]
  have hj' : (testBudget M (κ^2/16) (B₀*M):ℝ) ≤ exp (3*(d:ℝ)) := by
    apply hj.trans
    rw [show 3*(d:ℝ) = (b+d)+d + (d-b) by ring,exp_add,exp_add]
    apply le_trans (mul_le_mul hu (hsize.trans hpoly) (by positivity) (exp_pos _).le)
    apply le_mul_of_one_le_right (by positivity) (one_le_exp (by change b≤(d:ℝ) at hdb; linarith))
  have hslots' : D₀*(d:ℝ)*k+1 ≤ exp (d:ℝ) := by
    apply le_trans _ hslots
    nlinarith only [mul_le_mul_of_nonneg_left hk' (mul_nonneg hD hd0),hd2]
  change (testBudget M (κ^2/16) (B₀*M):ℝ)*((D₀*d*k+1)*exp (-(K*d))) ≤ exp (-(c*d))
  apply (mul_le_mul hj' (mul_le_mul_of_nonneg_right hslots' (exp_pos _).le) (by positivity) (exp_pos _).le).trans
  rw [← exp_add,← exp_add]; apply exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hK hd0]
end PredictiveMemory.LowerFamily
