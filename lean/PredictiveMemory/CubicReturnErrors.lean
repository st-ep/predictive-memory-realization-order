import PredictiveMemory.CubicReturnCutoffs
noncomputable section
open Real Filter
namespace PredictiveMemory.BPhysical.ReturnBudget
open Asymptotic

theorem mask_decay {γ b₁ b₂ t M c β ν : ℝ} (g0 : 0 ≤ γ) (gb : γ < b₁*β) (hb : 0 ≤ b₁)
    (hβ : 0 ≤ β) (hν : β ≤ ν) (hM : 1 ≤ M) (hc : 0 < c) :
    Decay (b₁*β) (fun N => (select b₁ b₂ t M N).maskError (cap γ N) M c ν (horizon N)) := by
  let z := (γ+b₁*β)/2
  have gz : γ < z := by dsimp [z]; linarith
  have zb : z < b₁*β := by dsimp [z]; linarith
  have mk := (mask_cost g0 hM).raise gz
  have pref := (Price.of_major ((major_cap_mul g0 4).add (Major.const g0 1))).raise gz
  have p := (mk.mul pref (Eventually.of_forall fun _ => by positivity)).mul (horizon_cost g0 gz)
    (Eventually.of_forall fun N => pow_nonneg (sq_nonneg (N:ℝ)) _)
  have tail := cutoff_tail hb hβ hν hc (fun N => le_refl (ceiling b₁ N))
  apply (tail.price_mul p zb (Eventually.of_forall fun _ => (exp_pos _).le)).mono
  refine Eventually.of_forall fun N => le_of_eq ?_
  dsimp [Indices.maskError,Indices.maskMass,select]; ring

theorem source_decay {γ b₁ b₂ t M c β ν : ℝ} (g0 : 0 ≤ γ) (gb : γ < b₁) (bz : b₁ < b₂*β) (b₂0 : 0 ≤ b₂)
    (hβ : 0 ≤ β) (hν : β ≤ ν) (hM : 1 ≤ M) (hc : 0 < c) :
    Decay (b₂*β) (fun N => (select b₁ b₂ t M N).sourceError (cap γ N) M c ν (horizon N)) := by
  have b0 := g0.trans gb.le
  have m := Price.of_major (Major.const b0 ((2*π/8)*(2*M)))
  have B := Price.of_major (Major.ceiling b0)
  have p := (m.mul B (Eventually.of_forall fun N => Nat.cast_nonneg _)).mul (horizon_cost g0 gb)
    (Eventually.of_forall fun N => pow_nonneg (sq_nonneg (N:ℝ)) _)
  have tail := cutoff_tail b₂0 hβ hν hc (fun N => le_refl (ceiling b₂ N))
  apply (tail.price_mul p bz (Eventually.of_forall fun _ => (exp_pos _).le)).mono
  refine Eventually.of_forall fun N => le_of_eq ?_
  dsimp [Indices.sourceError,select]; ring

theorem band_decay {γ b₁ b₂ t M c β ν : ℝ} (g0 : 0 ≤ γ) (gb : γ < b₁) (bz : b₁ < b₂*β)
    (b₂0 : 0 < b₂) (hβ : 0 < β) (β1 : β < 1) (hν : β ≤ ν) (hM : 1 ≤ M) (hc : 0 < c) :
    Decay (b₂*β) (fun N => (select b₁ b₂ t M N).bandError (cap γ N) M c ν (horizon N)) := by
  let i := select b₁ b₂ t M
  have z0 := mul_pos b₂0 hβ
  have z2 : b₂*β < b₂ := (mul_lt_of_lt_one_right b₂0 β1)
  have low := (band_interpolation_decay (b₁:=b₁) (b₂:=b₂) (t:=t) hM).lower z2
  have tail := cutoff_tail b₂0.le hβ.le hν hc (fun N => Nat.le_succ (ceiling b₂ N))
  have both := tail.add z0 low
  have nonneg (N) : 0 ≤ exp (-c*((i N).cut+1:ℕ)^ν) +
      (i N).bandMass M*(attenuation M)^((i N).attenuationDegree+1) := by
    unfold Indices.bandMass base; positivity [(attenuation_bounds hM).1]
  have z := both.price_mul (band_norm_cost (b₂:=b₂) (t:=t) g0 gb hM) bz (Eventually.of_forall nonneg)
  simpa only [Indices.bandError,mul_comm ((i _).bandNorm _ _ _),i] using z

end PredictiveMemory.BPhysical.ReturnBudget
