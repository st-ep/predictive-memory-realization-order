import PredictiveMemory.BPhysicalRateSampling
import PredictiveMemory.BPhysicalBandForcing

/-! Explicit scalar budgets for the four approximations to both return tests.
The cutoffs and interpolation rules are selected before any input or span. -/
noncomputable section
open Real Set
namespace PredictiveMemory.BPhysical.ReturnBudget

def radius := (|FilterSampling.target RootDetector.rate|+1)/2
def poleWidth := min (1/7:ℝ) (radius/(32*exp 2))
def attenuation (M : ℝ) := min (BandForcing.aperture M) (1/(32*exp 2))
def ratio := |FilterSampling.target RootDetector.rate|/radius
def base := 16*exp 1

theorem radius_bounds : |FilterSampling.target RootDetector.rate| < radius ∧ radius < 1 := by
  have ht := FilterSampling.target_abs RootDetector.rate_pos
  dsimp [radius]; constructor <;> linarith only [ht]

theorem ratio_mem : ratio ∈ Set.Ico (0:ℝ) 1 := by
  have hp := (abs_nonneg _).trans_lt radius_bounds.1
  exact ⟨div_nonneg (abs_nonneg _) hp.le,(div_lt_one hp).mpr radius_bounds.1⟩

theorem pole_width_bounds :
    0 < poleWidth ∧ poleWidth ≤ 1/7 ∧ poleWidth/radius ≤ 1/2 ∧ base*(poleWidth/radius) ≤ exp (-1) := by
  have hp := (abs_nonneg _).trans_lt radius_bounds.1
  have hb : 1 ≤ exp 1 := one_le_exp (by norm_num)
  have heq : exp 2=exp 1*exp 1 := by rw [←exp_add]; norm_num
  have he : 1 ≤ exp 2 := one_le_exp (by norm_num)
  refine ⟨lt_min (by norm_num) (div_pos hp (by positivity)),min_le_left ..,?_,?_⟩
  · apply (div_le_iff₀ hp).mpr
    apply (min_le_right ..).trans
    apply (div_le_iff₀ (show 0 < 32*exp 2 by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left he hp.le,hp]
  · have h := div_le_div_of_nonneg_right (min_le_right (1/7:ℝ) (radius/(32*exp 2))) hp.le
    unfold base
    apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 16*exp 1)).trans
    rw [exp_neg,heq]
    field_simp; nlinarith [exp_pos 1]

theorem attenuation_bounds {M : ℝ} (hM : 1 ≤ M) : 0 < attenuation M ∧ attenuation M ≤ BandForcing.aperture M ∧
    attenuation M ≤ 1 ∧ base*attenuation M ≤ exp (-1) := by
  have he : 1 ≤ exp 2 := one_le_exp (by norm_num)
  have heq : exp 2=exp 1*exp 1 := by rw [←exp_add]; norm_num
  refine ⟨lt_min (BandForcing.aperture_pos hM) (by positivity),min_le_left ..,?_,?_⟩
  · apply (min_le_right ..).trans; apply (div_le_iff₀ (show 0 < 32*exp 2 by positivity)).mpr; linarith only [he]
  · apply (mul_le_mul_of_nonneg_left (min_le_right (BandForcing.aperture M) (1/(32*exp 2))) (by unfold base; positivity)).trans
    rw [exp_neg,heq,base]; field_simp; nlinarith [exp_pos 1]

structure Indices where
  outer : ℕ
  inner : ℕ
  cut : ℕ
  rateDegree : ℕ
  attenuationDegree : ℕ
  signedDegree : ℕ
  rateAccuracy : ℝ

namespace Indices
variable (i : Indices)

def maskMass (K : ℕ) (M : ℝ) := ((K:ℝ)+1)^2*M^(4*K)
def maskError (K : ℕ) (M c β D : ℝ) := ((K:ℝ)+1)^2*((4*K:ℕ)+1:ℝ)*exp (-c*(i.outer:ℝ)^β)*D^(2*K)*M^(4*K)

def rateNorm (K : ℕ) (D : ℝ) := RateWords.priceU K i.outer radius D
def rateMass (K : ℕ) (D : ℝ) :=
  exp (((i.rateDegree:ℝ)+log (i.rateNorm K D)+i.rateAccuracy+i.rateDegree*log poleWidth⁻¹+2)*log base+
    i.rateDegree*log poleWidth⁻¹)
def rateError (K : ℕ) (D : ℝ) :=
  exp (-i.rateAccuracy)+i.rateNorm K D*ratio^(i.rateDegree+1)/(1-ratio)

def sourceError (K : ℕ) (M c β D : ℝ) :=
  ((2*π/8)*(2*(exp (-c*(i.inner:ℝ)^β)*M))*(i.outer:ℝ))*D^(2*K)
def bandNorm (K : ℕ) (M D : ℝ) :=
  D^(2*K)*exp (MaskSpectrum.frequencyCost (1+2*M)*(i.outer:ℝ))
def bandMass (M : ℝ) := base^i.attenuationDegree * (attenuation M)⁻¹^i.cut
def bandError (K : ℕ) (M c β D : ℝ) :=
  (exp (-c*((i.cut+1:ℕ):ℝ)^β)+i.bandMass M*(attenuation M)^(i.attenuationDegree+1))*i.bandNorm K M D

def signedMass (K : ℕ) := (32768*((2*K:ℕ)+1:ℝ)*((i.signedDegree:ℝ)+1)*(2*i.signedDegree+1))^(2*K)*
  exp (MaskSpectrum.frequencyCost 6*(i.outer:ℝ))
def signedError (K : ℕ) := (2*K:ℕ)*(1/2:ℝ)^i.signedDegree*((i.signedDegree:ℝ)+1)^(2*K)

def totalMass (K : ℕ) (M D : ℝ) := maskMass K M*i.rateMass K D*i.bandMass M*i.signedMass K
def totalError (K : ℕ) (M c β D : ℝ) := i.maskError K M c β D+
  maskMass K M*(i.rateError K D+i.rateMass K D*(i.sourceError K M c β D+i.bandError K M c β D+i.bandMass M*i.signedError K))

structure Valid (i : Indices) (D : ℝ) : Prop where
  span : 1 ≤ D
  accuracy : 0 ≤ i.rateAccuracy
  attenuation_pos : 1 ≤ i.attenuationDegree
  truncation : i.cut ≤ i.attenuationDegree
  signed_pos : 1 ≤ i.signedDegree
  signed_span : D^2 ≤ (i.signedDegree:ℝ)

end Indices
end PredictiveMemory.BPhysical.ReturnBudget
