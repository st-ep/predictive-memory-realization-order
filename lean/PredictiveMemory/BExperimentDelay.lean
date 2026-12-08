import PredictiveMemory.BExperimentSpan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! A real polynomial concentrated near the interior delay coordinate x=2/3.
The quartic window uses a finite cosine sum in the centered spatial argument.
Its denominator is needed only for its tail bound, never at the peak. -/

noncomputable section
open Real Set Polynomial Polynomial.Chebyshev

namespace PredictiveMemory.CubicExperiment

private def cosineWindow (n : ℕ) (θ : ℝ) : ℝ :=
  (∑ j ∈ Finset.range n, cos (2*j*θ)) / n

private theorem cosineWindow_global {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    |cosineWindow n θ| ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [cosineWindow, abs_div, abs_of_pos hn', div_le_one hn']
  apply (Finset.abs_sum_le_sum_abs ..).trans
  simpa using Finset.sum_le_sum (s := Finset.range n) (fun j _ => abs_cos_le_one (2*j*θ))

private theorem cosineWindow_telescope (n : ℕ) (θ : ℝ) :
    2*sin θ*(∑ j ∈ Finset.range n, cos (2*j*θ)) = sin ((2*n-1)*θ) + sin θ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    have hplus := Real.sin_add (2*n*θ) θ
    have hminus := Real.sin_sub (2*n*θ) θ
    rw [show (2*((n:ℝ)+1)-1)*θ = 2*n*θ+θ by ring,
      show (2*(n:ℝ)-1)*θ = 2*n*θ-θ by ring]
    linarith only [hplus,hminus]

private theorem cosineWindow_tail {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    |cosineWindow n θ| * |sin θ| ≤ 1/n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := congrArg abs (cosineWindow_telescope n θ)
  have htri := (abs_add_le (sin ((2*n-1)*θ)) (sin θ)).trans
    (add_le_add (abs_sin_le_one _) (abs_sin_le_one _))
  simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  rw [cosineWindow,abs_div,abs_of_pos hn',div_mul_eq_mul_div]
  apply (div_le_div_iff_of_pos_right hn').mpr
  linarith only [h,htri]

private theorem cosineWindow_near {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : |z| ≤ 1)
    (hnear : n*|z| ≤ 1/16) : 1/2 ≤ cosineWindow n (arcsin z) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ht : |arcsin z| ≤ π/2 := abs_le.mpr ⟨neg_pi_div_two_le_arcsin _,arcsin_le_pi_div_two _⟩
  have hs := mul_abs_le_abs_sin ht
  rw [sin_arcsin (abs_le.mp hz).1 (abs_le.mp hz).2] at hs
  have hθ : |arcsin z| ≤ π/2 * |z| := by
    have hh := mul_le_mul_of_nonneg_left hs pi_pos.le
    field_simp at hh
    linarith only [hh]
  have ht' : 2*(n:ℝ)*|arcsin z| ≤ π/3 := by
    have h := mul_le_mul_of_nonneg_left hθ hn'.le
    have h' := mul_le_mul_of_nonneg_right hnear pi_pos.le
    nlinarith only [h,h',pi_pos]
  have hbound (j : ℕ) (hj : j ∈ Finset.range n) : 1/2 ≤ cos (2*j*arcsin z) := by
    have hj' : (j:ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hj).le
    have hpos : 0 ≤ 2*(j:ℝ) := by positivity
    rw [← Real.cos_abs]
    apply (le_of_eq Real.cos_pi_div_three.symm).trans
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [pi_pos])
    rw [abs_mul, abs_of_nonneg hpos]
    have hh := mul_le_mul_of_nonneg_right hj' (abs_nonneg (arcsin z))
    linarith only [hh,ht']
  rw [cosineWindow, le_div_iff₀ hn']
  simpa [mul_comm] using Finset.sum_le_sum hbound

/-- A polynomial in the centered displacement. For |z|≤1 it is the
Cesàro average of cos(2j asin z), including the removable value one at zero. -/
def delayPolynomial (n : ℕ) : ℝ[X] :=
  C (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, C ((-1 : ℝ)^j) * T ℝ (2*(j:ℤ))

private theorem eval_delayPolynomial {z : ℝ} (hz : |z| ≤ 1) (n : ℕ) :
    (delayPolynomial n).eval z = cosineWindow n (arcsin z) := by
  have hangle : z = cos (π/2-arcsin z) := by
    rw [cos_pi_div_two_sub, sin_arcsin (abs_le.mp hz).1 (abs_le.mp hz).2]
  simp only [delayPolynomial, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finset_sum, cosineWindow, div_eq_mul_inv]
  rw [mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  nth_rw 1 [hangle]
  rw [T_real_cos]
  push_cast
  rw [show 2*(j:ℝ)*(π/2-arcsin z) = j*π-2*j*arcsin z by ring, cos_sub, sin_nat_mul_pi,
    cos_nat_mul_pi]
  simp [← mul_assoc, ← mul_pow]

private def q (n : ℕ) : ℝ := 256*n

def delayCenter (n : ℕ) : ℝ := q n * log (3/2)

private def delayX (n : ℕ) (z : ℝ) : ℝ := exp (-z / q n)
private def centeredX (n : ℕ) (z : ℝ) : ℝ := 3/2*delayX n z - 1

private def delayEnvelope (n : ℕ) (z : ℝ) : ℝ :=
  ((27/4 : ℝ)*(delayX n z)^2*(1-delayX n z))^(128*n)

/-- The envelope has its maximum at x=2/3; the fourth power of the
localized polynomial makes the kernel nonnegative on all real inputs. -/
def delay (n : ℕ) (z : ℝ) : ℝ :=
  delayEnvelope n z * (delayPolynomial n |>.eval (centeredX n z))^4

private theorem delayX_mem (n : ℕ) {z : ℝ} (hz : 0 ≤ z) : delayX n z ∈ Icc 0 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) (by unfold q; positivity))⟩

private theorem centeredX_mem (n : ℕ) {z : ℝ} (hz : 0 ≤ z) : |centeredX n z| ≤ 1 := by
  have hx := delayX_mem n hz
  rw [centeredX,abs_le]
  constructor <;> linarith [hx.1,hx.2]

private theorem envelopeBase {x : ℝ} (hx : x ∈ Icc 0 1) :
    (27/4 : ℝ)*x^2*(1-x) ∈ Icc 0 1 := by
  constructor
  · positivity [sub_nonneg.mpr hx.2]
  · nlinarith only [mul_nonneg (sq_nonneg (3*x-2)) (show 0 ≤ 3*x+1 by linarith [hx.1])]

private theorem delayEnvelope_mem (n : ℕ) {z : ℝ} (hz : 0 ≤ z) : delayEnvelope n z ∈ Icc 0 1 := by
  have h := envelopeBase (delayX_mem n hz)
  exact ⟨pow_nonneg h.1 _, pow_le_one₀ h.1 h.2⟩

private theorem centeredX_relative {n : ℕ} (hn : 0 < n) (z : ℝ) :
    centeredX n z = exp (-(z-delayCenter n)/q n)-1 := by
  have hq : q n ≠ 0 := by unfold q; positivity
  unfold centeredX delayX delayCenter
  rw [show -(z-q n*log (3/2))/q n = log (3/2) + (-z/q n) by field_simp; ring,
    exp_add, exp_log (by norm_num : (0:ℝ)<3/2)]

theorem delay_mem {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : 0 ≤ z) : delay n z ∈ Icc 0 1 := by
  have hx := centeredX_mem n hz
  have he := delayEnvelope_mem n hz
  rw [delay, eval_delayPolynomial hx, Set.mem_Icc]
  refine ⟨mul_nonneg he.1 (by positivity), ?_⟩
  rw [← (show Even (4:ℕ) by decide).pow_abs]
  exact mul_le_one₀ he.2 (pow_nonneg (abs_nonneg _) _) (pow_le_one₀ (abs_nonneg _) (cosineWindow_global hn _))

theorem delay_near {n : ℕ} (hn : 2 ≤ n) {z : ℝ} (hz : 0 ≤ z)
    (hdelta : |z-delayCenter n| ≤ 4) : 1/32 ≤ delay n z := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  have hq : 0 < q n := by dsimp [q]; positivity
  let w := centeredX n z
  have hw : |w| ≤ 8 / q n := by
    rw [show w = exp (-(z-delayCenter n)/q n)-1 from centeredX_relative hn0 z]
    have ha : |-(z-delayCenter n)/q n| ≤ 4/q n := by
      rw [abs_div,abs_neg,abs_of_pos hq]
      exact div_le_div_of_nonneg_right hdelta hq.le
    have h := Real.abs_exp_sub_one_le (ha.trans (by
      rw [div_le_one hq]; dsimp [q]; linarith))
    calc
      _ ≤ _ := h
      _ ≤ 2*(4/q n) := mul_le_mul_of_nonneg_left ha (by norm_num)
      _ = _ := by ring
  have hr : (n:ℝ)*|w| ≤ 1/32 := by
    have h := (le_div_iff₀ hq).mp hw
    dsimp [q] at h; linarith only [h]
  have hsmall : |w| ≤ 1/32 := by
    nlinarith only [hr,mul_le_mul_of_nonneg_right hn' (abs_nonneg w),abs_nonneg w]
  have hY := cosineWindow_near hn0 (centeredX_mem n hz) (show (n:ℝ)*|w| ≤ 1/16 by linarith)
  let x := delayX n z
  let base := (27/4 : ℝ)*x^2*(1-x)
  have hb : base ∈ Icc 0 1 := envelopeBase (delayX_mem n hz)
  have hid : 1-base = w^2*(3+2*w) := by
    dsimp [w, x, base, centeredX]; ring
  have hbound : (128*n:ℝ)*(1-base) ≤ 1/2 := by
    have hw' : w ≤ 1/32 := (le_abs_self _).trans hsmall
    have h1 : 1-base ≤ 4*|w|^2 := by
      rw [hid,sq_abs]
      nlinarith only [mul_le_mul_of_nonneg_left hw' (sq_nonneg w)]
    have h2 := mul_le_mul hr hsmall (abs_nonneg w) (by norm_num : (0:ℝ)≤1/32)
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 128*n)
    nlinarith only [h2,h3]
  have hber := one_add_mul_le_pow (show (-2:ℝ) ≤ base-1 by linarith [hb.1]) (128*n)
  have henv : 1/2 ≤ delayEnvelope n z := by
    change 1/2 ≤ base^_
    push_cast at hber
    rw [show 1+(base-1) = base by ring] at hber
    linarith only [hber,hbound]
  rw [delay, eval_delayPolynomial (centeredX_mem n hz)]
  have hw4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hY 4
  norm_num at hw4
  calc
    1/32 = (1/2)*(1/16 : ℝ) := by norm_num
    _ ≤ _ := mul_le_mul henv hw4 (by norm_num) (delayEnvelope_mem n hz).1

/-- The unexpanded envelope supplies an exponential bound after any delay. -/
theorem delay_exp_bound {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : 0 ≤ z) :
    delay n z ≤ exp (128*n*log (27/4) - z) := by
  let x := delayX n z
  have hx := delayX_mem n hz
  have hq : q n ≠ 0 := by unfold q; positivity
  have he : delayEnvelope n z ≤ ((27/4 : ℝ)*x^2)^(128*n) := by
    exact pow_le_pow_left₀ (envelopeBase hx).1 (mul_le_of_le_one_right (by positivity)
      (by linarith only [hx.1] : 1-x ≤ 1)) _
  have hpoly := pow_le_one₀ (abs_nonneg _) (cosineWindow_global hn (arcsin (centeredX n z))) (n:=4)
  rw [(show Even (4:ℕ) by decide).pow_abs] at hpoly
  refine (mul_le_of_le_one_right (delayEnvelope_mem n hz).1
    (by rwa [eval_delayPolynomial (centeredX_mem n hz)] : (delayPolynomial n |>.eval (centeredX n z))^4 ≤ 1)).trans (he.trans_eq ?_)
  dsimp [x,delayX]
  nth_rw 1 [← exp_log (by norm_num : (0:ℝ)<27/4)]
  rw [← exp_nat_mul,← exp_add,← exp_nat_mul]
  congr 1
  dsimp [q]
  push_cast
  field_simp
  ring

private theorem centeredX_dist {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : z-delayCenter n ≤ 4*q n) :
    |z-delayCenter n| ≤ 5*q n*|centeredX n z| := by
  have hq : 0 < q n := by dsimp [q]; positivity
  let s := (z-delayCenter n)/q n
  have hs : s ≤ 4 := (div_le_iff₀ hq).mpr hz
  have he : centeredX n z = exp (-s)-1 := by rw [centeredX_relative hn]; dsimp [s]; rw [neg_div]
  have hd : z-delayCenter n = s*q n := by dsimp [s]; field_simp
  rw [he,hd,abs_mul,abs_of_pos hq]
  suffices h : |s| ≤ 5*|exp (-s)-1| by nlinarith only [mul_le_mul_of_nonneg_right h hq.le]
  by_cases h0 : 0 ≤ s
  · rw [abs_of_nonneg h0,abs_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr (by linarith)))]
    have hx := Real.add_one_le_exp s
    have h := mul_le_mul_of_nonneg_left hx (exp_pos (-s)).le
    rw [← exp_add,neg_add_cancel,exp_zero] at h
    have h' := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr h0)))
    nlinarith only [h,h']
  · have hx := Real.add_one_le_exp (-s)
    rw [abs_of_nonpos (le_of_not_ge h0),abs_of_nonneg (by linarith : 0 ≤ exp (-s)-1)]
    linarith only [hx,le_of_not_ge h0]

/-- Uniform quartic localization, including observed times far beyond the
delay. The numerical constant is fixed independently of the scale. -/
theorem delay_quartic {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : 0 ≤ z) :
    delay n z ≤ (1281:ℝ)^4 / (1+|z-delayCenter n|)^4 := by
  have hc : 0 < delayCenter n := by unfold delayCenter q; positivity [log_pos (by norm_num : (1:ℝ)<3/2)]
  have ht : 0 < (1+|z-delayCenter n|)^4 := by positivity
  apply (le_div_iff₀ ht).mpr
  by_cases hclose : z-delayCenter n ≤ 4*q n
  · let w := centeredX n z
    let v := cosineWindow n (arcsin w)
    have hx := centeredX_mem n hz
    have h₁ : |v| ≤ 1 := cosineWindow_global hn _
    have h₂ := cosineWindow_tail hn (arcsin w)
    rw [sin_arcsin (abs_le.mp hx).1 (abs_le.mp hx).2] at h₂
    have h₃ := centeredX_dist hn hclose
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    change |v| * |w| ≤ 1/n at h₂
    change _ ≤ 5*q n*|w| at h₃
    have h₄ := mul_le_mul_of_nonneg_left h₃ (abs_nonneg v)
    have h₅ := (le_div_iff₀ hn').mp h₂
    have h₆ : |v| * (1+|z-delayCenter n|) ≤ 1281 := by
      dsimp [q] at h₄
      nlinarith only [h₁,h₄,h₅]
    have h₇ := pow_le_pow_left₀ (show 0 ≤ |v| * (1+|z-delayCenter n|) by positivity) h₆ 4
    have hE := (delayEnvelope_mem n hz).2
    rw [mul_pow,(show Even (4:ℕ) by decide).pow_abs] at h₇
    rw [delay,eval_delayPolynomial hx]
    change delayEnvelope n z * v^4 * _ ≤ _
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) hE) ht.le).trans h₇
  · have hlarge : 4*q n ≤ z := by linarith [lt_of_not_ge hclose]
    have hlog : log (27/4) ≤ 4 := (log_le_iff_le_exp (by norm_num : (0:ℝ)<27/4)).mpr (by linarith only [quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ)≤4)])
    have hlate := (delay_exp_bound hn hz).trans (exp_le_exp.mpr (show 128*n*log (27/4)-z ≤ -z/2 by
      dsimp [q] at hlarge
      nlinarith only [hlarge,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n : (0:ℝ)≤n)]))
    have hd := (show 0 ≤ z-delayCenter n by
      have hq : 0 ≤ q n := by unfold q; positivity
      linarith [lt_of_not_ge hclose])
    rw [abs_of_nonneg hd]
    have hbound := Real.pow_div_factorial_le_exp ((1+z)/2) (show 0 ≤ (1+z)/2 by linarith) 4
    norm_num at hbound
    have hE := le_trans (exp_le_exp.mpr (by norm_num : (1:ℝ)/2 ≤ 1)) exp_one_lt_three.le
    have hexp : exp (-z/2)*exp ((1+z)/2) = exp (1/2) := by rw [← exp_add]; congr 1; ring
    have h' : exp (-z/2)*(1+z)^4 ≤ 384*exp (1/2) := by
      rw [← hexp]
      have h := mul_le_mul_of_nonneg_left hbound (exp_pos (-z/2)).le
      linarith only [h]
    calc
      _ ≤ exp (-z/2)*(1+z)^4 := by
        apply mul_le_mul hlate (pow_le_pow_left₀ (by linarith) (by linarith) 4)
          (by positivity) (exp_pos _).le
      _ ≤ _ := h'.trans (by linarith only [hE])

private theorem window_representation {n : ℕ} (hn : 0 < n) :
    MonomialRepresentation (fun x => (delayPolynomial n).eval (3/2*x-1)) (2*n) (15^(2*n)) := by
  have hbase (j : ℕ) (hj : j ∈ Finset.range n) :
      MonomialRepresentation
        (fun x => (-1:ℝ)^j * (T ℝ (2*(j:ℤ))).eval (3/2*x-1)) (2*n) (15^(2*n)) := by
    have hl : log (3/4) ≤ 1 := (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/4)).trans (by norm_num)
    have h := (chebyshev_monomials (log (3/4)) hl (2*j)).scale ((-1:ℝ)^j)
    rw [exp_log (by norm_num : (0:ℝ)<3/4)] at h
    norm_num at h
    have hd : 2*j ≤ 2*n := by have := Finset.mem_range.mp hj; omega
    exact h.mono hd (pow_le_pow_right₀ (by norm_num) hd)
  have hr := (MonomialRepresentation.finsetSum (Finset.range n) _ _ (2*n) hbase).scale (n:ℝ)⁻¹
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  simpa [delayPolynomial,Polynomial.eval_finset_sum,abs_of_pos (inv_pos.mpr hn'),
    mul_assoc,← mul_assoc (n:ℝ)⁻¹ _ _,inv_mul_cancel₀ hn'.ne'] using hr

private def envelopePoly (n : ℕ) (x : ℝ) := ((27/4 : ℝ)*(1-x))^(128*n)

private theorem envelope_representation (n : ℕ) :
    MonomialRepresentation (envelopePoly n) (128*n) ((27/2 : ℝ)^(128*n)) := by
  have h₀ := (MonomialRepresentation.single 1 0).mono (show 0 ≤ 1 by decide) le_rfl
  have h₁ := MonomialRepresentation.single (-1) 1
  have hconst := (h₀.add h₁).scale (27/4 : ℝ)
  have hrep : MonomialRepresentation (fun x => (27/4 : ℝ)*(1-x)) 1 (27/2) := by
    convert hconst using 1
    · ext x; ring
    · norm_num
  simpa [envelopePoly] using hrep.pow (128*n)

private theorem monomials_to_poles (n : ℕ) (z : ℝ) (p : List (ℕ × ℝ)) :
    exp (-z) * (p.map (fun t => t.2 * (delayX n z)^t.1)).sum =
      (p.map (fun t => t.2*exp (-(1+(t.1:ℝ)/(256*n))*z))).sum := by
  induction p with
  | nil => simp
  | cons t l ih =>
    have he : exp (-(1+(t.1:ℝ)/(256*n))*z) = exp (-z)*(delayX n z)^t.1 := by
      rw [delayX,← exp_nat_mul,← exp_add]
      congr 1
      unfold q
      ring
    simp only [List.map_cons,List.sum_cons,mul_add,ih,he]
    ring

/-- The localized delay has no growing registers. Each term in its signed
sum is one normalized physical pole. The coefficient bound is exponential
in the scale, uniformly in the summand count. -/
theorem delay_poles {n : ℕ} (hn : 0 < n) :
    ∃ p : List (ℕ × ℝ), (∀ term ∈ p, 1+(term.1:ℝ)/(256*n) ∈ Icc 1 2) ∧
      (p.map (fun term => |term.2|)).sum ≤ 15^(136*n) ∧
      ∀ z, delay n z = (p.map (fun term => term.2*exp (-(1+(term.1:ℝ)/(256*n))*z))).sum := by
  have hrep := (envelope_representation n).mul ((window_representation hn).pow 4)
  obtain ⟨p,hdeg,hweight,heval⟩ := hrep
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hq : q n ≠ 0 := by unfold q; positivity
  refine ⟨p, ?_, ?_, ?_⟩
  · intro a ha
    have h := hdeg a ha
    have h' : (a.1:ℝ) ≤ 256*n := by exact_mod_cast (by omega : a.1 ≤ 256*n)
    have hu := (div_le_one (by positivity : (0:ℝ) < 256*n)).mpr h'
    exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩
  · apply hweight.trans
    calc
      (27/2 : ℝ)^(128*n)*(15^(2*n))^4 ≤ (15:ℝ)^(128*n)*(15^(2*n))^4 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
  · intro z
    have hx : ((delayX n z)^2)^(128*n) = exp (-z) := by
      simp only [delayX,← exp_nat_mul]
      congr 1; dsimp [q]; push_cast; field_simp; ring
    have henv : delayEnvelope n z = exp (-z)*envelopePoly n (delayX n z) := by
      rw [delayEnvelope,envelopePoly,← hx,← mul_pow]
      congr 1
      ring
    calc
      delay n z = exp (-z) * (envelopePoly n (delayX n z) *
          (delayPolynomial n).eval (3/2*delayX n z-1)^4) := by
        change delayEnvelope n z * _ = _
        rw [henv,mul_assoc]
        rfl
      _ = exp (-z) * (p.map (fun term => term.2 * (delayX n z)^term.1)).sum :=
        congrArg (exp (-z) * ·) (heval (delayX n z)).symm
      _ = _ := monomials_to_poles n z p

theorem delayCenter_eq (n : ℕ) : delayCenter n = (256*log (3/2))*(n:ℝ) := by
  unfold delayCenter q; ring

theorem delay_continuous (n : ℕ) : Continuous (delay n) := by
  unfold delay delayEnvelope centeredX delayX
  fun_prop

end PredictiveMemory.CubicExperiment
