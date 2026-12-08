import PredictiveMemory.CubicPhaseRetained

noncomputable section
open Real Filter Set Finset
namespace PredictiveMemory.CubicExperiment.PhaseGate
open ScoreDesign

theorem fixed_tail_dominates {c β h d : ℝ} (hc : 0 < c) (hd : 0 < d) (hb : 0 < β) (hh : h < β) :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℝ, d ≤ b →
      2*(N:ℝ)^h ≤ (tailCost c β/2)*((N:ℝ)*b/Packing.margin N)^β := by
  let C := (tailCost c β/4)*d^β
  have cp : 0 < C := by dsimp [C]; positivity [tailCost_pos hc β]
  have lp := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop 0
  have little := (isLittleO_log_rpow_rpow_atTop (4*β) (sub_pos.mpr hh)).bound cp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually little,lp,eventually_ge_atTop 2] with N hL hlog hn b hb'
  have np : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  change 0 < log (N:ℝ) at hlog
  have tp : 0 < Packing.margin N := pow_pos hlog 4
  simp only [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg hlog.le _),abs_of_nonneg (rpow_nonneg np.le _)] at hL
  have id : (Packing.margin N)^β = (log (N:ℝ))^(4*β) := by
    unfold Packing.margin; rw [← rpow_natCast,← rpow_mul hlog.le]; norm_num
  rw [div_rpow (mul_nonneg np.le (hd.le.trans hb')) tp.le,
    mul_rpow np.le (hd.le.trans hb'),mul_div_assoc',le_div_iff₀ (rpow_pos_of_pos tp _),id]
  have hh' := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 2*(N:ℝ)^h)
  have y := rpow_le_rpow hd.le hb' hb.le
  have z := mul_le_mul_of_nonneg_left y (mul_nonneg (tailCost_pos hc β).le (rpow_nonneg np.le β))
  have eq : (N:ℝ)^h*(N:ℝ)^(β-h)=(N:ℝ)^β := by rw [← rpow_add np]; congr 1; ring
  dsimp only [C] at hh'
  nlinarith only [hh',z,congrArg (fun v : ℝ => tailCost c β*d^β*v) eq]

theorem suppress_eventually {a c d r h : ℝ} (s : Scales a) (hc : 0 < c) (hd : 0 < d)
    (he : s.e < r) (hh : h < s.β₀) (hp : 0 < h) :
    ∀ᶠ N : ℕ in atTop, ∀ (b : ℝ), b ∈ Set.Icc 0 4 →
      let t := tailCost c s.β₀*((N:ℝ)*b/Packing.margin N)^s.β₀
      let W := exp (log 4-t)
      let G := 2^armPower s.k*exp (8*(armPower s.k:ℝ)*(N:ℝ)^s.dStar*sqrt b)
      W*G ≤ exp ((N:ℝ)^r/2) ∧
        (d ≤ b → W ≤ exp (-((N:ℝ)^h)) ∧ W*G ≤ exp ((N:ℝ)^r/2-(N:ℝ)^h)) := by
  have hb : 1/2 < s.β₀ := (le_max_right ..).trans_lt s.tails.1
  have bk : 0 < armPower s.k := by dsimp [armPower]; positivity [s.depth_pos]
  let K : ℝ := 8*(armPower s.k:ℝ)
  have kp : 0 < K := by dsimp [K]; positivity
  have pc := tailCost_pos hc s.β₀
  have cost := BPhysical.negative_displacement_eventually kp (half_pos pc) hb s.tails.2.2 (θ:=1) zero_lt_one
  have e0 : 0 < s.e := s.span.1.trans s.span.2.2.1
  have r0 := e0.trans he
  have grow := (tendsto_rpow_atTop (sub_pos.mpr he)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  let cons := log 4 + (armPower s.k:ℝ)*log 2
  have lg := ((tendsto_rpow_atTop r0).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (4*cons)
  have gn := ((tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (log 4)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually cost,fixed_tail_dominates hc hd (by linarith : 0 < s.β₀) hh,
    grow.eventually_ge_atTop 4,lg,gn,eventually_ge_atTop 2] with N hn ft gr cg gh N₂ b hbb
  have np : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ch := hn b hbb.1
  have sc := mul_le_mul_of_nonneg_left gr (rpow_nonneg np.le s.e)
  change (N:ℝ)^s.e*4 ≤ (N:ℝ)^s.e*(N:ℝ)^(r-s.e) at sc
  rw [← rpow_add np,add_sub_cancel] at sc
  let z := ((N:ℝ)*b/Packing.margin N)^s.β₀
  have zp : 0 ≤ z := rpow_nonneg (div_nonneg (mul_nonneg np.le hbb.1) (by unfold Packing.margin; positivity)) _
  have nonn := mul_nonneg pc.le zp
  have eq : (2:ℝ)^armPower s.k = exp ((armPower s.k:ℝ)*log 2) := by rw [exp_nat_mul,exp_log (by norm_num : 0 < (2:ℝ))]
  dsimp only
  rw [eq,← exp_add,← exp_add]
  dsimp only [K] at ch
  change 8*(armPower s.k:ℝ)*(N:ℝ)^s.dStar*sqrt b-tailCost c s.β₀/2*z ≤ 1*(N:ℝ)^s.e at ch
  change 4*cons ≤ (N:ℝ)^r at cg
  dsimp only [cons] at cg
  refine ⟨exp_le_exp.mpr (by change log 4-_ * z+(_+_) ≤ _; linarith only [ch,sc,cg,nonn]),fun hdb => ?_⟩
  have pay := ft b hdb
  change 2*(N:ℝ)^h ≤ tailCost c s.β₀/2*z at pay
  change log 4 ≤ (N:ℝ)^h at gh
  have nh := rpow_nonneg np.le h
  constructor <;> apply exp_le_exp.mpr
  · change log 4-tailCost c s.β₀*z ≤ _
    linarith only [pay,gh,nonn,nh]
  · change log 4-_ * z+(_+_) ≤ _
    linarith only [ch,sc,cg,pay,nh]

end PredictiveMemory.CubicExperiment.PhaseGate
