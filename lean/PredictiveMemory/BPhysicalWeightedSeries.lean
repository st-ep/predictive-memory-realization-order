import PredictiveMemory.BPhysicalCoefficientSampling
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Quantitative weighted power-series estimates for the second simultaneous
filter sampling, at the Fourier attenuation parameter `z=1`. -/

noncomputable section
open Real Finset
namespace PredictiveMemory.BPhysical.WeightedSeries

def weight (c β : ℝ) (k : ℕ) : ℝ := exp (c*(k:ℝ)^β)
def term (c β : ℝ) (a : ℕ → ℂ) (k : ℕ) : ℝ := ‖a k‖ * weight c β k
def mass (c β : ℝ) (a : ℕ → ℂ) : ℝ := ∑' k, term c β a k
def convolute (a b : ℕ → ℂ) (k : ℕ) : ℂ := ∑ ij ∈ antidiagonal k, a ij.1 * b ij.2

theorem weight_ge_one {c : ℝ} (hc : 0 ≤ c) (β : ℝ) (k : ℕ) : 1 ≤ weight c β k :=
  Real.one_le_exp (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem weight_add {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (i j : ℕ) :
    weight c β (i+j) ≤ weight c β i * weight c β j := by
  simp only [weight,← exp_add,Nat.cast_add,← mul_add,exp_le_exp]
  exact mul_le_mul_of_nonneg_left (Real.rpow_add_le_add_rpow (by positivity) (by positivity) hβ hβ') hc

private theorem term_nonneg (c β : ℝ) (a : ℕ → ℂ) (k : ℕ) : 0 ≤ term c β a k :=
  mul_nonneg (norm_nonneg _) (exp_pos _).le

/-- The weight of a Cauchy-product coefficient is paid for by the convolution
of the absolute weighted majorants. No endpoint or age enters this estimate. -/
theorem product_term {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (a b : ℕ → ℂ) (k : ℕ) : term c β (convolute a b) k ≤
      ∑ ij ∈ antidiagonal k, term c β a ij.1 * term c β b ij.2 := by
  unfold term convolute
  apply (mul_le_mul_of_nonneg_right (norm_sum_le ..) (exp_pos _).le).trans
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro ij hij
  rw [norm_mul]
  have hw := weight_add hc hβ hβ' ij.1 ij.2
  rw [mem_antidiagonal.mp hij] at hw
  calc
    _ ≤ ‖a ij.1‖ * ‖b ij.2‖ * (weight c β ij.1 * weight c β ij.2) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by ring

theorem product {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    {a b : ℕ → ℂ} (ha : Summable (term c β a)) (hb : Summable (term c β b)) :
    Summable (term c β (convolute a b)) ∧ mass c β (convolute a b) ≤ mass c β a * mass c β b := by
  have hpair := Summable.mul_of_nonneg ha hb (term_nonneg c β a) (term_nonneg c β b)
  have hmajor := summable_sum_mul_antidiagonal_of_summable_mul hpair
  have hs := hmajor.of_nonneg_of_le (term_nonneg c β (convolute a b)) (product_term hc hβ hβ' a b)
  refine ⟨hs,?_⟩
  unfold mass
  rw [ha.tsum_mul_tsum_eq_tsum_sum_antidiagonal hb hpair]
  exact hs.tsum_mono hmajor (product_term hc hβ hβ' a b)

/-- Uniform omission of the high-frequency tail at the undeformed value `z=1`. -/
theorem tail {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β) {a : ℕ → ℂ} (ha : Summable (term c β a))
    (D : ℕ) : ‖∑' k, a (k+D)‖ ≤ exp (-c*(D:ℝ)^β) * mass c β a := by
  let v := exp (-c*(D:ℝ)^β)
  have hv : 0 ≤ v := (exp_pos _).le
  have hm (k : ℕ) : ‖a (k+D)‖ ≤ v*term c β a (k+D) := by
    unfold term
    calc
      _ = ‖a (k+D)‖ * (v*weight c β D) := by simp [v,weight,← exp_add]
      _ ≤ ‖a (k+D)‖ * (v*weight c β (k+D)) := by
        gcongr
        unfold weight
        gcongr
        exact_mod_cast Nat.le_add_left D k
      _ = _ := by ring
  have htail := (summable_nat_add_iff D).mpr ha
  have hmajor := htail.mul_left v
  have hnorm := hmajor.of_nonneg_of_le (fun k => norm_nonneg (a (k+D))) hm
  apply (norm_tsum_le_tsum_norm hnorm).trans
  apply (hnorm.tsum_mono hmajor hm).trans
  rw [tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ hv
  have h := ha.sum_add_tsum_nat_add D
  dsimp [mass]
  linarith [sum_nonneg (s:=range D) (fun i _ => term_nonneg c β a i)]

def value (a : ℕ → ℂ) (z : ℂ) : ℂ := ∑' k, a k * z^k

theorem abs_summable {c β : ℝ} (hc : 0 ≤ c) {a : ℕ → ℂ} (ha : Summable (term c β a))
    {z : ℂ} (hz : ‖z‖ ≤ 1) : Summable fun k => ‖a k*z^k‖ := by
  apply ha.of_nonneg_of_le (fun k => norm_nonneg _)
  intro k
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left ((pow_le_one₀ (norm_nonneg _) hz).trans (weight_ge_one hc β k)) (norm_nonneg _)

theorem product_value {c β : ℝ} (hc : 0 ≤ c) {a b : ℕ → ℂ}
    (ha : Summable (term c β a)) (hb : Summable (term c β b)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    value (convolute a b) z = value a z * value b z := by
  unfold value
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (abs_summable hc ha hz) (abs_summable hc hb hz)]
  apply tsum_congr
  intro k
  rw [convolute,Finset.sum_mul]
  apply sum_congr rfl
  intro ij hij
  rw [← mem_antidiagonal.mp hij,pow_add]
  ring

def power (a : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0 => fun k => if k=0 then 1 else 0
  | n+1 => convolute (power a n) a

theorem power_bound {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) (hβ' : β ≤ 1)
    {a : ℕ → ℂ} (ha : Summable (term c β a)) (n : ℕ) :
    Summable (term c β (power a n)) ∧ mass c β (power a n) ≤ mass c β a^n := by
  induction n with
  | zero =>
    have h (k : ℕ) : term c β (power a 0) k = if k=0 then 1 else 0 := by
      cases k <;> simp [power,term,weight,Real.zero_rpow hβ.ne']
    simp only [mass,funext h]
    simp
    exact (hasSum_ite_eq (0:ℕ) (1:ℝ)).summable
  | succ n ih =>
    obtain ⟨hs,hm⟩ := product hc hβ.le hβ' ih.1 ha
    refine ⟨hs,hm.trans ?_⟩
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ih.2 (tsum_nonneg (term_nonneg c β a))

theorem power_value {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) (hβ' : β ≤ 1)
    {a : ℕ → ℂ} (ha : Summable (term c β a)) (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    value (power a n) z = (value a z)^n := by
  induction n with
  | zero => simp [power,value,ite_mul]
  | succ n ih => rw [power,product_value hc (power_bound hc hβ hβ' ha n).1 ha hz,ih,pow_succ]

def expCoeff (a : ℕ → ℂ) (k : ℕ) : ℂ := ∑' n, power a n k / (n.factorial:ℂ)

private def major (c β : ℝ) (a : ℕ → ℂ) (nk : ℕ × ℕ) : ℝ :=
  term c β (power a nk.1) nk.2 / nk.1.factorial

private theorem major_nonneg (c β : ℝ) (a : ℕ → ℂ) (nk : ℕ × ℕ) : 0 ≤ major c β a nk :=
  div_nonneg (term_nonneg ..) (Nat.cast_nonneg _)

set_option maxHeartbeats 600000 in
private theorem major_sum {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) (hβ' : β ≤ 1)
    {a : ℕ → ℂ} (ha : Summable (term c β a)) :
    Summable (major c β a) ∧ (∑' nk, major c β a nk) ≤ exp (mass c β a) := by
  have hrow (n : ℕ) : Summable fun k => major c β a (n,k) := by
    change Summable fun k => term c β (power a n) k / (n.factorial:ℝ)
    exact (power_bound hc hβ hβ' ha n).1.div_const _
  have hmass (n : ℕ) : (∑' k, major c β a (n,k)) ≤ (mass c β a)^n / n.factorial := by
    simp only [major,tsum_div_const]
    exact div_le_div_of_nonneg_right (power_bound hc hβ hβ' ha n).2 (Nat.cast_nonneg _)
  have he := Real.summable_pow_div_factorial (mass c β a)
  have houter := he.of_nonneg_of_le (fun n => tsum_nonneg fun k => major_nonneg c β a (n,k)) hmass
  have hs := (summable_prod_of_nonneg (major_nonneg c β a)).mpr ⟨hrow,houter⟩
  refine ⟨hs,?_⟩
  rw [hs.tsum_prod,Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  exact houter.tsum_mono he hmass

theorem expCoeff_summable {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) (hβ' : β ≤ 1)
    {a : ℕ → ℂ} (ha : Summable (term c β a)) (k : ℕ) :
    Summable (fun n => power a n k/(n.factorial:ℂ)) := by
  apply Summable.of_norm
  apply ((major_sum hc hβ hβ' ha).1.prod_symm.prod_factor k).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  simp only [major,term,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (norm_nonneg _) (weight_ge_one hc β k)) (Nat.cast_nonneg _)

private theorem term_exp_bound {c β : ℝ} (hc : 0 ≤ c) {a : ℕ → ℂ} (hs : Summable (major c β a))
    (k : ℕ) : term c β (expCoeff a) k ≤ ∑' n, major c β a (n,k) := by
  have hcol : Summable fun n => major c β a (n,k) := hs.prod_symm.prod_factor k
  have h1 (n : ℕ) : ‖power a n k / (n.factorial:ℂ)‖ ≤ major c β a (n,k) := by
    simp only [major,term,norm_div,Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact le_mul_of_one_le_right (norm_nonneg _) (weight_ge_one hc β k)
  have hn := hcol.of_nonneg_of_le (fun n => norm_nonneg (power a n k / (n.factorial:ℂ))) h1
  apply (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hn) (exp_pos _).le).trans_eq
  rw [← tsum_mul_right]
  apply tsum_congr
  intro n
  simp only [major,term,weight,norm_div,Complex.norm_natCast]
  ring

/-- Submultiplicativity gives an exponential bound for the entire power
series of each outer Fourier atom with complex-valued filtered coordinates. -/
theorem exponential_mass {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) (hβ' : β ≤ 1)
    {a : ℕ → ℂ} (ha : Summable (term c β a)) :
    Summable (term c β (expCoeff a)) ∧ mass c β (expCoeff a) ≤ exp (mass c β a) := by
  obtain ⟨hmajor,hM⟩ := major_sum hc hβ hβ' ha
  have he := term_exp_bound hc hmajor
  have houter := hmajor.prod_symm.prod
  have hs := houter.of_nonneg_of_le (term_nonneg c β (expCoeff a)) he
  refine ⟨hs,(hs.tsum_mono houter he).trans ?_⟩
  change (∑' k, ∑' n, major c β a (n,k)) ≤ _
  rw [Summable.tsum_comm (f:=fun n k => major c β a (n,k)) hmajor,← hmajor.tsum_prod]
  exact hM

set_option maxHeartbeats 600000 in
theorem exp_value {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) (hβ' : β ≤ 1)
    {a : ℕ → ℂ} (ha : Summable (term c β a)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    value (expCoeff a) z = Complex.exp (value a z) := by
  let F := fun nk : ℕ × ℕ => power a nk.1 nk.2 / (nk.1.factorial:ℂ) * z^nk.2
  have hF : Summable F := by
    apply Summable.of_norm
    apply (major_sum hc hβ hβ' ha).1.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro nk
    simp only [F,major,term,norm_mul,norm_div,Complex.norm_natCast,norm_pow]
    calc
      _ ≤ (‖power a nk.1 nk.2‖ / nk.1.factorial) * weight c β nk.2 :=
        mul_le_mul_of_nonneg_left ((pow_le_one₀ (norm_nonneg _) hz).trans (weight_ge_one hc β _)) (by positivity)
      _ = _ := by ring
  change (∑' k, (∑' n, power a n k / (n.factorial:ℂ))*z^k) = _
  simp_rw [← tsum_mul_right]
  change (∑' k, ∑' n, F (n,k)) = _
  rw [Summable.tsum_comm (f:=fun n k => F (n,k)) hF,Complex.exp_eq_exp_ℂ,NormedSpace.exp_eq_tsum_div]
  apply tsum_congr
  intro n
  rw [← power_value hc hβ hβ' ha n hz]
  simp only [F,value,← tsum_div_const]
  exact tsum_congr fun k => by ring

/-- On the small real sampling nodes, the unweighted tail also has the
geometric gain from the node radius. -/
theorem nodal_tail {c β : ℝ} (hc : 0 ≤ c) {a : ℕ → ℂ} (ha : Summable (term c β a))
    {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ h) (n : ℕ) :
    ‖value a z - ∑ k ∈ range n, a k*z^k‖ ≤ h^n * mass c β a := by
  have hs := (abs_summable hc ha (hz.trans hh')).of_norm
  have htail := (summable_nat_add_iff n).mpr ha
  have hcomp (k : ℕ) : ‖a (k+n)*z^(k+n)‖ ≤ h^n*term c β a (k+n) := by
    rw [norm_mul,norm_pow,pow_add]
    have hk := pow_le_one₀ (norm_nonneg z) (hz.trans hh') (n:=k)
    have hn := pow_le_pow_left₀ (norm_nonneg z) hz n
    have hp := mul_le_mul hk hn (pow_nonneg (norm_nonneg z) n) zero_le_one
    simp only [one_mul] at hp
    calc
      _ ≤ ‖a (k+n)‖ * h^n := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ ≤ _ := by
        rw [mul_comm _ (h^n)]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hh n)
        exact le_mul_of_one_le_right (norm_nonneg _) (weight_ge_one hc β _)
  have hm := htail.mul_left (h^n)
  have hnorm := hm.of_nonneg_of_le (fun k => norm_nonneg (a (k+n)*z^(k+n))) hcomp
  have e := hs.sum_add_tsum_nat_add n
  change (∑ k ∈ range n, a k*z^k) + (∑' k, a (k+n)*z^(k+n)) = value a z at e
  rw [← e,add_sub_cancel_left]
  apply (norm_tsum_le_tsum_norm hnorm).trans
  apply (hnorm.tsum_mono hm hcomp).trans
  rw [tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hh n)
  have h := ha.sum_add_tsum_nat_add n
  dsimp [mass]
  linarith [sum_nonneg (s:=range n) (fun i _ => term_nonneg c β a i)]

/-- Recover the undeformed value of a weighted series from a single
fixed array of real, small attenuation parameters. The first term is the
weighted cutoff tail and the second is the real-node interpolation error. -/
theorem sample_one {c β h : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β) (hh : 0 < h) (hh' : h ≤ 1)
    {d D : ℕ} (hd : 1 ≤ d) (hDd : D ≤ d) {a : ℕ → ℂ} (ha : Summable (term c β a)) :
    ‖(∑ i ∈ range (d+1), (CoefficientSampling.weight d D h (fun _ => 1) i:ℂ) *
      value a (h*CoefficientSampling.node d i)) - value a 1‖ ≤
      (exp (-c*((D+1:ℕ):ℝ)^β) + (16*exp 1)^d * h⁻¹^D * h^(d+1))*mass c β a := by
  have hdp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hn (i : ℕ) (hi : i ∈ range (d+1)) : 0 ≤ h*CoefficientSampling.node d i ∧ h*CoefficientSampling.node d i ≤ h := by
    dsimp [CoefficientSampling.node]
    refine ⟨by positivity,mul_le_of_le_one_right hh.le ((div_le_one hdp).mpr ?_)⟩
    exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hmass : 0 ≤ mass c β a := tsum_nonneg (term_nonneg c β a)
  have he := CoefficientSampling.functional_error hd hDd hh hh' (mul_nonneg (pow_nonneg hh.le (d+1)) hmass)
    (fun _ => 1) (by simp) (value a) a (fun i hi => by
      rw [← Complex.ofReal_mul]
      apply nodal_tail hc ha hh.le hh' _ (d+1)
      simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn i hi).1] using (hn i hi).2)
  have hz := (abs_summable hc ha (z:=1) (by simp)).of_norm
  simp only [one_pow,mul_one] at hz
  have hsum := hz.sum_add_tsum_nat_add (D+1)
  have ht := tail hc hβ ha (D+1)
  simp only [Complex.ofReal_one,one_mul] at he
  have hv : value a 1 = (∑ k ∈ range (D+1), a k) + ∑' k, a (k+(D+1)) := by
    simpa only [value,one_pow,mul_one] using hsum.symm
  calc
    _ ≤ ‖(∑ i ∈ range (d+1), (CoefficientSampling.weight d D h (fun _ => 1) i:ℂ) *
        value a (h*CoefficientSampling.node d i)) - ∑ k ∈ range (D+1), a k‖ +
        ‖(∑ k ∈ range (D+1), a k)-value a 1‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ _ := by
      rw [hv,sub_add_cancel_left,norm_neg]
      nlinarith only [he,ht]

end PredictiveMemory.BPhysical.WeightedSeries
