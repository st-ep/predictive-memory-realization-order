import PredictiveMemory.CubicDesignAtScale

/-! The arbitrary-cut constant is independent of period, bank count and
population size. Both small residuals are absorbed at fixed parameters
before the physical gain is compared with the tolerance. -/
noncomputable section
open Set MeasureTheory Real Filter
open scoped NNReal Topology
namespace PredictiveMemory.CubicExperiment.Packing
open ScoreDesign

theorem one_sub_exp_neg {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x/2 ≤ 1-exp (-x) := by
  have ex := add_one_le_exp x
  have h : exp (-x) ≤ 1/(1+x) := by
    rw [exp_neg,← one_div]; apply one_div_le_one_div_of_le (by linarith) (by linarith)
  have frac : x/2 ≤ 1-1/(1+x) := by
    apply (le_sub_iff_add_le).mpr
    rw [← le_sub_iff_add_le',div_le_iff₀ (by linarith : 0 < 1+x)]
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr hx')]
  linarith only [frac,h]

theorem smoothing_charge {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) {m : ℕ}
    (hm : log (1/a) ≤ a*(m:ℝ)/16) {b : ℝ} (hb : 0 ≤ b) :
    exp (-a*(m:ℝ)/16)*(b/(1-exp (-(a/2)*windowLength))) ≤ (4/windowLength)*b := by
  have ht : 0 < windowLength := by norm_num [windowLength]
  have x : 0 < a/2*windowLength := by positivity
  have xu : a/2*windowLength ≤ 1 := by unfold windowLength; linarith
  have den := one_sub_exp_neg x.le xu
  rw [neg_mul (a/2)] 
  have hden : 0 < 1-exp (-(a/2*windowLength)) := (by positivity : 0 < (a/2*windowLength)/2).trans_le den
  have he : exp (-a*(m:ℝ)/16) ≤ a := by
    have hh := exp_le_exp.mpr (neg_le_neg hm)
    rw [exp_neg (log (1/a)),exp_log (by positivity : 0 < 1/a),one_div,inv_inv] at hh
    simpa only [neg_mul,neg_div] using hh
  rw [← mul_div_assoc,div_le_iff₀ hden]
  have h := mul_le_mul_of_nonneg_left den (mul_nonneg (by positivity : 0 ≤ 4/windowLength) hb)
  have id : 4/windowLength*b*(a/2*windowLength/2)=a*b := by unfold windowLength; ring
  exact (mul_le_mul_of_nonneg_right he hb).trans (id ▸ h)

theorem tailConst_scale (k : ℕ) {X : ℝ} (hX : 1 ≤ X) :
    tailConst k 1 X ≤ tailConst k 1 1*X := by
  have g : gateChange k 1 X ≤ gateChange k 1 1*X := by unfold gateChange; nlinarith only [hX]
  have a : markedChange k 1 X ≤ markedChange k 1 1*X := by
    have p := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (10:ℝ)*3^(2*k+1))
    have q := le_mul_of_one_le_right (by unfold crudeArm; positivity : 0 ≤ 9*crudeArm k) hX
    unfold markedChange; linarith only [p,q]
  have b : recentConst k 1 X ≤ recentConst k 1 1*X := by
    apply (mul_le_mul_of_nonneg_left a (by unfold crudeArm; positivity : 0 ≤ 2*(crudeArm k*10))).trans_eq
    unfold recentConst; ring
  have q := le_mul_of_one_le_right (by unfold oldConst crudeArm freeDecay; positivity : 0 ≤ 2*oldConst k) hX
  have p := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (4:ℝ)^(4*k+1)*(4*k+1).factorial)
  unfold tailConst; linarith only [p,q]

theorem late_charge {a : ℝ} (s : Scales a) :
    ∀ᶠ N : ℕ in atTop, 4*tailConst s.k 1 ((N:ℝ)^2)*exp (delayPrice*N-cutUnit*N/4) ≤
      ((N:ℝ)^(-widthCost s))^2 := by
  let C := 4*tailConst s.k 1 1
  have cp : 0 ≤ C := by unfold C tailConst oldConst recentConst markedChange gateChange crudeArm freeDecay; positivity
  let d := 2*widthCost s
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2+d) 1 zero_lt_one).comp tendsto_natCast_atTop_atTop
  have h' := (h.const_mul C).eventually_le_const (by simpa : C*0 < (1:ℝ))
  filter_upwards [h',eventually_ge_atTop 1] with N hh nn
  have npos : 0 < (N:ℝ) := by exact_mod_cast nn
  have n1 : 1 ≤ (N:ℝ) := by exact_mod_cast nn
  have p := tailConst_scale s.k (one_le_pow₀ n1 (n:=2))
  have eqE : delayPrice*(N:ℝ)-cutUnit*N/4 = -(N:ℝ) := by unfold cutUnit; ring
  rw [eqE]
  have bd : C*((N:ℝ)^(2+d)*exp (-(N:ℝ))) ≤ 1 := by simpa only [Function.comp_apply,neg_one_mul] using hh
  have eqn : (N:ℝ)^(2+d)=(N:ℝ)^2*(N:ℝ)^d := by rw [rpow_add npos, show (2:ℝ)=(2:ℕ) by norm_num,rpow_natCast]
  rw [eqn] at bd
  have ww : ((N:ℝ)^(-widthCost s))^2 = 1/(N:ℝ)^d := by
    rw [← rpow_mul_natCast npos.le,one_div,← rpow_neg npos.le]
    dsimp [d]; congr 1; push_cast; ring
  rw [ww,le_div_iff₀ (rpow_pos_of_pos npos d)]
  have pay := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p (by norm_num : 0 ≤ (4:ℝ))) (exp_pos (-(N:ℝ))).le) (rpow_nonneg npos.le d)
  apply pay.trans
  dsimp [C] at bd
  linarith only [bd]

def handConstant (k : ℕ) (B : ℝ) : ℝ :=
  (3*(4/windowLength)+2*(cutUnit/(delayUnit*windowLength)+1))*stripFactor k ((1281:ℝ)^4) B+1

theorem handConstant_nonneg (k : ℕ) (B : ℝ) : 0 ≤ handConstant k B := by
  unfold handConstant
  positivity [cutUnit_pos,delayUnit_pos,show 0 < windowLength by norm_num [windowLength],stripFactor_nonneg (B:=B) k (by norm_num : 0 ≤ (1281:ℝ)^4)]

end PredictiveMemory.CubicExperiment.Packing
