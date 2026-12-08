import PredictiveMemory.CubicReturnSignedBounds
import PredictiveMemory.CubicReturnErrors

/-! Numerical choices for one common pair of continuously running filters.
Every cutoff, pole interpolation rule and signed insertion degree is fixed
before the root translation, input and observation times. -/
noncomputable section
open Real Filter
namespace PredictiveMemory.BPhysical.ReturnBudget
open CubicExperiment Asymptotic

theorem indices_eventually {a : ℝ} (s : Scales a) {M c ν : ℝ} (hM : 1 ≤ M)
    (hc : 0 < c) (hν : s.β ≤ ν) :
    ∀ᶠ N : ℕ in atTop, ∃ i : Indices, i.Valid (horizon N) ∧
      i.totalMass (cap s.γ N) M (horizon N) ≤ exp N ∧
      i.totalError (cap s.γ N) M c ν (horizon N) ≤ exp (-((N:ℝ)^s.α)) := by
  obtain ⟨g0,_,ge,ea,_,e1⟩ := s.span
  obtain ⟨β0,β1,_,ab,bb,b₂1⟩ := s.fourier
  have gb := ge.trans ea
  have a₁ : s.α < s.b₁*s.β := (div_lt_iff₀ β0).mp ab
  have bp : 0 < s.b₁ := (div_pos (g0.trans gb) β0).trans ab
  have dp : 0 < s.b₂ := by
    by_contra! no; exact (bp.trans bb).not_ge (mul_nonpos_of_nonneg_of_nonpos β0.le no)
  have b₁₂ : s.b₁ < s.b₂*s.β := by simpa only [mul_comm] using bb
  have b12 := b₁₂.trans (mul_lt_of_lt_one_right dp β1)
  have b1 := mul_lt_of_lt_one_right bp β1
  let t := (s.b₁+s.b₂*s.β)/2
  let v := (s.α+s.b₁*s.β)/2
  have tlo : s.b₁ < t := by dsimp [t]; linarith only [b₁₂]
  have thi : t < s.b₂*s.β := by dsimp [t]; linarith only [b₁₂]
  have t2 := thi.trans (mul_lt_of_lt_one_right dp β1)
  have vlo : s.α < v := by dsimp [v]; linarith only [a₁]
  have vhi : v < s.b₁*s.β := by dsimp [v]; linarith only [a₁]
  have vt := (vhi.trans b1).trans tlo
  have g₁ := (gb.trans a₁).trans b1
  let z := s.b₂*s.β
  have zp : 0 < z := mul_pos dp β0
  have z4 : z < 4 := (mul_lt_of_lt_one_right dp β1).trans (b₂1.trans (by norm_num))
  let i := select s.b₁ s.b₂ t M
  let K := cap s.γ
  obtain ⟨sm,se⟩ := signed_budget g0 g₁ (ge.trans (e1.trans (by norm_num))) i (fun _ => rfl) (fun _ => rfl)
  obtain ⟨rm,re⟩ := rate_costs (b₂:=s.b₂) (M:=M) g0.le g₁ tlo
  have bm := band_cost (b₁:=s.b₁) (t:=t) dp.le hM
  have mm := mask_cost g0.le hM
  have ah := attenuation_bounds hM
  have sm0 (N) : 0 ≤ (i N).signedMass (K N) := by unfold Indices.signedMass; positivity
  have se0 (N) : 0 ≤ (i N).signedError (K N) := by unfold Indices.signedError; positivity
  have bm0 (N) : 0 ≤ (i N).bandMass M := by unfold Indices.bandMass base; positivity [ah.1]
  have mp := ((mm.raise (g₁.trans b12)).mul (rm.raise t2) (Eventually.of_forall fun _ => (exp_pos _).le)).mul bm (Eventually.of_forall bm0)
  obtain ⟨C,_,mass⟩ := mp.mul (sm.raise b12) (Eventually.of_forall sm0)
  have mask := (mask_decay (b₂:=s.b₂) (t:=t) g0.le (gb.trans a₁) bp.le β0.le hν hM hc).lower vhi
  have src := source_decay (t:=t) g0.le g₁ b₁₂ dp.le β0.le hν hM hc
  have band := band_decay (t:=t) g0.le g₁ b₁₂ dp β0 β1 hν hM hc
  have tail := (se.price_mul bm (b₂1.trans (by norm_num)) (Eventually.of_forall se0)).lower z4
  have errors := (src.add zp band).add zp tail
  have h0 (N) : 0 ≤ (i N).sourceError (K N) M c ν (horizon N)+(i N).bandError (K N) M c ν (horizon N)+
      (i N).bandMass M*(i N).signedError (K N) := by
    dsimp only [Indices.sourceError,Indices.bandError,Indices.bandNorm]
    positivity [show 0 ≤ M from zero_le_one.trans hM,ah.1,bm0 N,se0 N,sq_nonneg (N:ℝ)]
  have correction := (errors.price_mul rm thi (Eventually.of_forall h0)).lower (vt.trans thi)
  have v0 := ((g0.trans gb).trans vlo)
  have inner := (re.lower vt).add v0 correction
  have rn0 (N) : 0 ≤ (i N).rateNorm (K N) (horizon N) := by unfold Indices.rateNorm RateWords.priceU horizon; positivity
  have pos (N) : 0 ≤ (i N).rateError (K N) (horizon N)+(i N).rateMass (K N) (horizon N)*
      ((i N).sourceError (K N) M c ν (horizon N)+(i N).bandError (K N) M c ν (horizon N)+(i N).bandMass M*(i N).signedError (K N)) := by
    unfold Indices.rateError
    positivity [rn0 N,ratio_mem.1,sub_pos.mpr ratio_mem.2,h0 N,exp_pos (((i N).rateDegree+log ((i N).rateNorm (K N) (horizon N))+
      (i N).rateAccuracy+(i N).rateDegree*log poleWidth⁻¹+2)*log base+(i N).rateDegree*log poleWidth⁻¹)]
  have total := mask.add v0 (inner.price_mul mm (gb.trans vlo) (Eventually.of_forall pos))
  obtain ⟨d,hd,error⟩ := total
  filter_upwards [selections_valid s.b₁ s.b₂ t M,mass,error,dominates b₂1 C zero_lt_one,dominates vlo 1 hd]
    with N valid mass error massPrice errorPrice
  refine ⟨i N,valid,mass.trans (exp_le_exp.mpr ?_),error.trans (exp_le_exp.mpr ?_)⟩
  · simpa [power] using massPrice
  · dsimp only [power] at errorPrice ⊢; linarith only [errorPrice]

end PredictiveMemory.BPhysical.ReturnBudget
