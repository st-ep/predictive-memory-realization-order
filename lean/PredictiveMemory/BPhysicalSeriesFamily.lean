import PredictiveMemory.BPhysicalFilteredSeries

/-! A majorized real-node family with measurable coefficients and a weighted
Fourier budget at every time. Only evaluation on the physical real parameter
interval is needed for the attenuation sampler. -/
noncomputable section
open Set Real Finset MeasureTheory
namespace PredictiveMemory.BPhysical.WeightedSeries

structure Family (c β U : ℝ) (f : ℝ → ℝ → ℂ) where
  a : ℝ → ℕ → ℂ
  meas : ∀ k, Measurable (fun t => a t k)
  sum : ∀ t, Summable (term c β (a t))
  cap : ∀ t, mass c β (a t) ≤ U
  eval : ∀ (t z : ℝ), |z| ≤ 1 → value (a t) (z:ℂ) = f t z

namespace Family
variable {c β U V : ℝ} {f g : ℝ → ℝ → ℂ}

def weaken (F : Family c β U f) (h : U ≤ V) : Family c β V f :=
  { F with cap := fun t => (F.cap t).trans h }

def congr (F : Family c β U f) (h : ∀ t z, f t z=g t z) : Family c β U g :=
  { F with eval := fun t z hz => (F.eval t z hz).trans (h t z) }

def monomial (k : ℕ) (v : ℝ → ℂ) (hm : Measurable v) (hv : ∀ t, ‖v t‖ ≤ U) :
    Family c β (U*weight c β k) (fun t z => v t*(z:ℂ)^k) where
  a t i := if i=k then v t else 0
  meas i := by split <;> first | exact hm | exact measurable_const
  sum t := by
    have eq (i : ℕ) : term c β (fun i => if i=k then v t else 0) i =
        if i=k then ‖v t‖*weight c β k else 0 := by split_ifs with h <;> simp_all [term]
    rw [funext eq]; exact (hasSum_ite_eq k _).summable
  cap t := by
    unfold mass
    have eq (i : ℕ) : term c β (fun i => if i=k then v t else 0) i =
        if i=k then ‖v t‖*weight c β k else 0 := by split_ifs with h <;> simp_all [term]
    simp_rw [eq]; rw [tsum_ite_eq]; exact mul_le_mul_of_nonneg_right (hv t) (exp_pos _).le
  eval t z _ := by simp [value,ite_mul]

def constant (hβ : 0 < β) (v : ℝ → ℂ) (hm : Measurable v) (hv : ∀ t, ‖v t‖ ≤ U) :
    Family c β U (fun t _ => v t) :=
  ((monomial (c:=c) (β:=β) 0 v hm hv).weaken (by simp [weight,zero_rpow hβ.ne'])).congr (by simp)

def scale (F : Family c β U f) (v : ℂ) : Family c β (‖v‖*U) (fun t z => v*f t z) where
  a t k := v*F.a t k
  meas k := measurable_const.mul (F.meas k)
  sum t := by change Summable (fun k => ‖v*F.a t k‖*weight c β k); simpa [term,mul_assoc] using (F.sum t).mul_left ‖v‖
  cap t := by
    simp only [mass,term,norm_mul,mul_assoc,tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (F.cap t) (norm_nonneg v)
  eval t z hz := by simp only [value,mul_assoc,tsum_mul_left]; exact congrArg (v*·) (F.eval t z hz)

def add (hc : 0 ≤ c) (F : Family c β U f) (G : Family c β V g) : Family c β (U+V) (fun t z => f t z+g t z) := by
  let a := fun t k => F.a t k+G.a t k
  have non (t k) : 0 ≤ term c β (a t) k := mul_nonneg (norm_nonneg _) (exp_pos _).le
  have le (t k) : term c β (a t) k ≤ term c β (F.a t) k+term c β (G.a t) k := by
    simpa [term,a,add_mul] using mul_le_mul_of_nonneg_right (norm_add_le (F.a t k) (G.a t k)) (exp_pos (c*(k:ℝ)^β)).le
  have hs (t) := ((F.sum t).add (G.sum t)).of_nonneg_of_le (non t) (le t)
  refine ⟨a,fun k => (F.meas k).add (G.meas k),hs,?_,?_⟩
  · intro t; apply ((hs t).tsum_le_tsum (le t) ((F.sum t).add (G.sum t))).trans
    rw [(F.sum t).tsum_add (G.sum t)]; exact add_le_add (F.cap t) (G.cap t)
  · intro t z hz; have h : ‖(z:ℂ)‖ ≤ 1 := by simpa [Real.norm_eq_abs] using hz
    simp only [value,a,add_mul]
    rw [(abs_summable hc (F.sum t) h).of_norm.tsum_add (abs_summable hc (G.sum t) h).of_norm]
    exact congrArg₂ (·+·) (F.eval t z hz) (G.eval t z hz)

def mul (hc : 0 ≤ c) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (F : Family c β U f) (G : Family c β V g) :
    Family c β (U*V) (fun t z => f t z*g t z) where
  a t := convolute (F.a t) (G.a t)
  meas k := Finset.measurable_sum _ fun ij _ => (F.meas ij.1).mul (G.meas ij.2)
  sum t := (product hc hβ hβ' (F.sum t) (G.sum t)).1
  cap t := (product hc hβ hβ' (F.sum t) (G.sum t)).2.trans
    (mul_le_mul (F.cap t) (G.cap t) (tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (exp_pos _).le)
      ((tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (exp_pos _).le).trans (F.cap t)))
  eval t z hz := by rw [product_value hc (F.sum t) (G.sum t) (by simpa [Real.norm_eq_abs] using hz),F.eval t z hz,G.eval t z hz]

def exponential (hc : 0 ≤ c) (hβ : 0 < β) (hβ' : β ≤ 1) (F : Family c β U f) :
    Family c β (exp U) (fun t z => Complex.exp (f t z)) where
  a t := expCoeff (F.a t)
  meas k := by
    have hm (n j) : Measurable (fun t => power (F.a t) n j) := by
      induction n generalizing j with
      | zero => exact measurable_const
      | succ n ih => exact Finset.measurable_sum (antidiagonal j) (fun ij _ => (ih ij.1).mul (F.meas ij.2))
    apply measurable_of_tendsto_metrizable (f:=fun N t => ∑ n ∈ range N,power (F.a t) n k/(n.factorial:ℂ))
      (fun N => Finset.measurable_sum _ fun n _ => (hm n k).div_const _)
    exact tendsto_pi_nhds.mpr fun t => (expCoeff_summable hc hβ hβ' (F.sum t) k).hasSum.tendsto_sum_nat
  sum t := (exponential_mass hc hβ hβ' (F.sum t)).1
  cap t := (exponential_mass hc hβ hβ' (F.sum t)).2.trans (exp_le_exp.mpr (F.cap t))
  eval t z hz := by rw [exp_value hc hβ hβ' (F.sum t) (by simpa [Real.norm_eq_abs] using hz),F.eval t z hz]

/-- Integrating a uniformly bounded family costs at most the measure of the
time domain, independently of the number of coefficients. -/
def integrate (hc : 0 ≤ c) (F : Family c β U f) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Family c β ((μ.real Set.univ)*U) (fun _ z => ∫ t, f t z ∂μ) := by
  let H := fun k t => term c β (F.a t) k
  have hH (k t) : 0 ≤ H k t := mul_nonneg (norm_nonneg _) (exp_pos _).le
  have hcap (t k) : H k t ≤ U := ((F.sum t).le_tsum k (fun _ _ => mul_nonneg (norm_nonneg _) (exp_pos _).le)).trans (F.cap t)
  have mH (k) : Integrable (H k) μ := (integrable_const U).mono' (((F.meas k).norm.mul_const _).aestronglyMeasurable)
    (ae_of_all _ (fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (hH ..)]; exact hcap t k))
  let b := fun k => ∫ t, H k t ∂μ
  have pos (k) : 0 ≤ b k := integral_nonneg (hH k)
  have bSum (s : Finset ℕ) : ∑ k ∈ s,b k ≤ (μ.real Set.univ)*U := by
    rw [show ∑ k ∈ s,b k = ∫ t, ∑ k ∈ s,H k t ∂μ from (integral_finset_sum s (fun k _ => mH k)).symm]
    apply (integral_mono_ae (integrable_finset_sum _ fun k _ => mH k) (integrable_const U)
      (ae_of_all _ fun t => ((F.sum t).sum_le_tsum s (fun _ _ => hH ..)).trans (F.cap t))).trans_eq
    simp
  have bs := summable_of_sum_le pos bSum
  let a := fun k => ∫ t, F.a t k ∂μ
  have ai (k) : Integrable (fun t => F.a t k) μ := (mH k).mono' (F.meas k).aestronglyMeasurable
    (ae_of_all _ fun t => le_mul_of_one_le_right (norm_nonneg _) (weight_ge_one hc β k))
  have major (k) : term c β a k ≤ b k := by
    unfold b H term a
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (exp_pos _).le
  have ha := bs.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (exp_pos _).le) major
  refine ⟨fun _ => a,fun _ => measurable_const,fun _ => ha,fun _ =>
    (ha.tsum_le_tsum major bs).trans (Real.tsum_le_of_sum_le pos bSum),?_⟩
  intro _ z hz
  have hnorm : ‖(z:ℂ)‖ ≤ 1 := by simpa [Real.norm_eq_abs] using hz
  let q := fun k t => F.a t k*(z:ℂ)^k
  have bound (k t) : ‖q k t‖ ≤ H k t := by
    rw [show ‖q k t‖=‖F.a t k‖*‖(z:ℂ)‖^k by simp [q]]
    exact mul_le_mul_of_nonneg_left ((pow_le_one₀ (norm_nonneg _) hnorm).trans (weight_ge_one hc β k)) (norm_nonneg _)
  have qi (k) : Integrable (q k) μ := (ai k).mul_const _
  have qs := bs.of_nonneg_of_le (fun k => integral_nonneg (fun t => norm_nonneg (q k t)))
    (fun k => integral_mono_ae (qi k).norm (mH k) (ae_of_all _ (bound k)))
  rw [show (fun t => f t z)=(fun t => ∑' k,q k t) from funext fun t => (F.eval t z hz).symm,
    ←integral_tsum_of_summable_integral_norm qi qs]
  exact tsum_congr fun k => (integral_mul_const _ _).symm

end Family
end PredictiveMemory.BPhysical.WeightedSeries
