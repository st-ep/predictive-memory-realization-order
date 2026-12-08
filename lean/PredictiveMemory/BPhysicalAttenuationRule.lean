import PredictiveMemory.BPhysicalReturnBudget
import PredictiveMemory.BPhysicalBandWordSeries

/-! One finite attenuation rule is shared by the two filter coordinates
and by all spans, words and histories at every sampled physical pole. -/
noncomputable section
open Set Real Finset
namespace PredictiveMemory.BPhysical.BandForcing
open CubicExperiment MaskSpectrum ReturnWords RootDetector ReturnGeometry ReturnBudget WeightedSeries

def zWeight (i : Indices) (M : ℝ) (j : ℕ) :=
  CoefficientSampling.weight i.attenuationDegree i.cut (attenuation M) (fun _ => 1) j

def zNode (i : Indices) (M : ℝ) (j : ℕ) := attenuation M*CoefficientSampling.node i.attenuationDegree j

theorem node_cap {i : Indices} {D M : ℝ} (hv : i.Valid D) (hM : 1 ≤ M) {j : ℕ} (hj : j ∈ range (i.attenuationDegree+1)) :
    |zNode i M j| ≤ attenuation M := by
  have h := attenuation_bounds hM
  have hd : 0 < (i.attenuationDegree:ℝ) := by exact_mod_cast hv.attenuation_pos
  unfold zNode CoefficientSampling.node
  rw [abs_of_nonneg (by positivity [h.1] : 0 ≤ attenuation M*((j:ℝ)/i.attenuationDegree))]
  apply mul_le_of_le_one_right h.1.le
  exact (div_le_one hd).mpr (by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj))

theorem zMass {i : Indices} {D M : ℝ} (hv : i.Valid D) (hM : 1 ≤ M) :
    (∑ j ∈ range (i.attenuationDegree+1), |zWeight i M j|) ≤ i.bandMass M :=
  CoefficientSampling.mass_bound hv.attenuation_pos hv.truncation (attenuation_bounds hM).1
    (attenuation_bounds hM).2.2.1 _ (fun _ _ => by norm_num)

theorem attenuation_word {p K : ℕ} {R x : ℝ} (A : Budget p R) (hx : |x| ≤ R) {i : Indices}
    (W : Word K i.outer) {D l : ℝ} (hv : i.Valid D) (hl : 0 ≤ l) (u : Input 1) (a b : Bool → ℝ)
    (hab : ∀ j, a j ≤ b j) (hd : ∀ j, b j-a j ≤ D) :
    |(∑ j ∈ range (i.attenuationDegree+1), zWeight i A.M j * bandWord W p x i.inner l u a b (zNode i A.M j))-
      bandWord W p x i.inner l u a b 1| ≤ i.bandError K A.M A.c (Gevrey.order p)⁻¹ D := by
  let F := wordFamily A hx W i.inner hl hv.span u a b hab hd
  have hp := Gevrey.Family.order_one p
  let w := zWeight i A.M
  let z := zNode i A.M
  have hh := attenuation_bounds A.M_ge
  have s := sample_one A.c_pos.le (inv_nonneg.mpr (zero_le_one.trans hp)) hh.1 hh.2.2.1 hv.attenuation_pos hv.truncation (F.sum 0)
  have en (j : ℕ) (hj : j ∈ range (i.attenuationDegree+1)) : value (F.a 0) (z j) =
      (bandWord W p x i.inner l u a b (z j):ℂ) := F.eval 0 _ ((node_cap hv A.M_ge hj).trans hh.2.2.1)
  have e1 : value (F.a 0) 1 = (bandWord W p x i.inner l u a b 1:ℂ) := by simpa using F.eval 0 1 (by norm_num)
  have p1 : 0 ≤ exp (-A.c*((i.cut+1:ℕ):ℝ)^(Gevrey.order p)⁻¹) +
      i.bandMass A.M*(attenuation A.M)^(i.attenuationDegree+1) := by
    unfold Indices.bandMass base; have h := hh.1; positivity
  calc
    _ = ‖(∑ j ∈ range (i.attenuationDegree+1), (w j:ℂ)*value (F.a 0) (z j))-value (F.a 0) 1‖ := by
      rw [e1]
      have h : (∑ j ∈ range (i.attenuationDegree+1), (w j:ℂ)*value (F.a 0) (z j)) =
          ((∑ j ∈ range (i.attenuationDegree+1), w j*bandWord W p x i.inner l u a b (z j):ℝ):ℂ) := by
        rw [Complex.ofReal_sum]; apply sum_congr rfl; intro j hj; rw [en j hj,Complex.ofReal_mul]
      rw [h,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    _ ≤ _ := by
      simpa only [w,z,zWeight,zNode,Complex.ofReal_mul,Indices.bandError,Indices.bandMass,base,Indices.bandNorm,wordCap,signalCap] using
        s.trans (mul_le_mul_of_nonneg_left (F.cap 0) p1)

end PredictiveMemory.BPhysical.BandForcing
