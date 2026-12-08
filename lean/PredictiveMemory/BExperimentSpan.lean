import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! The Chebyshev span window of Lemma I.1. The variable h is T₀/N. -/

noncomputable section
open Real Set Polynomial Polynomial.Chebyshev

namespace PredictiveMemory.CubicExperiment

private def phase (x : ℝ) : ℝ := arcosh (2*exp x-1)
private def slope (x : ℝ) : ℝ := 2*exp x / sqrt ((2*exp x-1)^2-1)

private theorem phase_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ phase x :=
  arcosh_nonneg (by linarith [one_le_exp hx])

private theorem phase_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt phase (slope x) x := by
  have h := (hasDerivAt_arcosh (show 2*exp x-1 ∈ Ioi 1 by
    exact show (1 : ℝ) < 2*exp x-1 by linarith [Real.one_lt_exp_iff.mpr hx])).comp x
    (((Real.hasDerivAt_exp x).const_mul 2).sub_const 1)
  simpa [phase, slope, div_eq_mul_inv, mul_comm] using h

private theorem phase_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : phase x ≤ phase y := by
  have hx' := one_le_exp hx
  have hy' := exp_le_exp.mpr hxy
  apply (arcosh_le_arcosh (by linarith) (by linarith)).mpr
  linarith

/-- On the upper half of a short positive interval the derivative is
comparable to the inverse square root of its length. -/
private theorem slope_bounds {h x : ℝ} (hh : 0 < h) (hh' : h ≤ 1)
    (hx : x ∈ Icc (h/2) h) : 1/(2*sqrt h) ≤ slope x ∧ slope x ≤ 6/sqrt h := by
  have hx' : 0 < x := by linarith [hx.1]
  have he := one_le_exp hx'.le
  have he' := Real.add_one_le_exp x
  have hemax : exp x ≤ 3 := (exp_le_exp.mpr (hx.2.trans hh')).trans exp_one_lt_three.le
  have hed : exp x-1 ≤ 2*h := by
    have he := Real.abs_exp_sub_one_le (x := x) (by simpa [abs_of_pos hx'] using hx.2.trans hh')
    simpa [abs_of_nonneg (sub_nonneg.mpr (one_le_exp hx'.le)), abs_of_pos hx', mul_comm] using
      (le_trans he (by rw [abs_of_pos hx']; linarith [hx.2] : 2*|x| ≤ 2*h))
  let rad := (2*exp x-1)^2-1
  have lower : h ≤ rad := by
    dsimp [rad]
    nlinarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr he), hx.1, he', hh.le]
  have upper : rad ≤ (4*sqrt h*exp x)^2 := by
    have he2 : exp x ≤ (exp x)^2 := by nlinarith only [mul_nonneg (exp_pos x).le (sub_nonneg.mpr he)]
    have hmul := mul_le_mul_of_nonneg_left hed (exp_pos x).le
    have hmul2 := mul_le_mul_of_nonneg_left he2 hh.le
    dsimp [rad]
    rw [mul_pow, mul_pow, sq_sqrt hh.le]
    nlinarith only [hmul,hmul2,mul_nonneg hh.le (sq_nonneg (exp x))]
  have hroot := sqrt_pos.mpr (hh.trans_le lower)
  have hs := sqrt_pos.mpr hh
  have hrootle : sqrt rad ≤ 4*sqrt h*exp x :=
    (Real.sqrt_le_iff).mpr ⟨by positivity,upper⟩
  constructor
  · apply (div_le_div_iff₀ (by positivity) hroot).mpr
    nlinarith only [hrootle]
  · apply (div_le_div_iff₀ hroot hs).mpr
    have h := sqrt_le_sqrt lower
    nlinarith only [h, mul_le_mul_of_nonneg_right hemax hs.le]

private theorem phase_increment {h x : ℝ} (hh : 0 < h) (hh' : h ≤ 1)
    (hx : x ∈ Icc (h/2) h) :
    (h-x)/(2*sqrt h) ≤ phase h - phase x ∧ phase h - phase x ≤ 6*(h-x)/sqrt h := by
  rcases hx.2.lt_or_eq with hlt | heq
  · have hder (z : ℝ) (hz : z ∈ Icc x h) : HasDerivAt phase (slope z) z :=
      phase_deriv (by linarith [hx.1,hz.1])
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope phase slope hlt
      (fun z hz => (hder z hz).continuousAt.continuousWithinAt)
      (fun z hz => hder z (Ioo_subset_Icc_self hz))
    have ⟨hl,hu⟩ := slope_bounds hh hh' ⟨hx.1.trans hc.1.le, hc.2.le⟩
    have he' := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp he
    rw [← he']
    constructor
    · convert mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hlt.le) using 1
      ring
    · convert mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hlt.le) using 1
      ring
  · simp [heq]

/-- The polynomial numerator, including the start of the oscillatory region. -/
def spanNumerator (N : ℕ) (x : ℝ) : ℝ :=
  (Polynomial.Chebyshev.T ℝ N).eval (2*exp x-1)

theorem spanNumerator_posSide (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    spanNumerator N x = cosh (N*phase x) := by
  have e : cosh (phase x) = 2*exp x-1 := cosh_arcosh (by linarith [one_le_exp hx])
  unfold spanNumerator
  rw [← e, T_real_cosh]
  simp

theorem spanNumerator_negSide (N : ℕ) {x : ℝ} (hx : x ≤ 0) : |spanNumerator N x| ≤ 1 := by
  have h₁ : -1 ≤ 2*exp x-1 := by linarith [exp_pos x]
  have h₂ : 2*exp x-1 ≤ 1 := by linarith [exp_le_one_iff.mpr hx]
  unfold spanNumerator
  rw [← cos_arccos h₁ h₂, T_real_cos]
  exact abs_cos_le_one _

/-- Multiplication by exp(−z) places the Chebyshev polynomial's physical
poles in [1,2] when z is measured in units of 1/N. -/
def spanKernel (N : ℕ) (h z : ℝ) : ℝ :=
  exp (-z) * (spanNumerator N (h-z/N) / spanNumerator N h)

theorem abs_spanKernel_le {N : ℕ} {h z : ℝ} (hh : 0 ≤ h) (hz : 0 ≤ z) :
    |spanKernel N h z| ≤ exp (-z) := by
  have hd : 1 ≤ spanNumerator N h := by rw [spanNumerator_posSide N hh]; exact one_le_cosh _
  have hnum : |spanNumerator N (h-z/N)| ≤ spanNumerator N h := by
    by_cases hp : 0 ≤ h-z/N
    · rw [spanNumerator_posSide N hp, spanNumerator_posSide N hh, abs_of_pos (cosh_pos _), cosh_le_cosh]
      have hl := phase_mono hp (sub_le_self _ (div_nonneg hz (Nat.cast_nonneg _)))
      simpa [abs_of_nonneg (phase_nonneg hp), abs_of_nonneg (phase_nonneg hh)] using
        mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    · exact (spanNumerator_negSide N (le_of_not_ge hp)).trans hd
  rw [spanKernel, abs_mul, abs_of_pos (exp_pos _), abs_div, abs_of_pos (zero_lt_one.trans_le hd)]
  exact mul_le_of_le_one_right (exp_pos _).le ((div_le_one (zero_lt_one.trans_le hd)).mpr hnum)

private theorem cosh_ratio {A B : ℝ} (hA : 0 ≤ A) (hle : A ≤ B) :
    exp (A-B) ≤ cosh A / cosh B ∧ cosh A / cosh B ≤ 2*exp (A-B) := by
  have hex₁ : exp (A-B)*exp B = exp A := by rw [← exp_add]; ring_nf
  have hex₂ : exp (A-B)*exp (-B) = exp (A-2*B) := by rw [← exp_add]; ring_nf
  constructor
  · rw [le_div_iff₀ (cosh_pos _), cosh_eq, cosh_eq]
    have h := exp_le_exp.mpr (show A-2*B ≤ -A by linarith)
    nlinarith only [hex₁,hex₂,h]
  · rw [div_le_iff₀ (cosh_pos _), cosh_eq, cosh_eq]
    have h := exp_le_exp.mpr (show -A ≤ A by linarith)
    nlinarith only [hex₁,hex₂,h,exp_pos (A-2*B)]

/-- Short spans lose at most exp(−z−6z/√h), while any fixed positive
lag in this interval contributes at most twice exp(−z−z/(2√h)). -/
theorem span_short {N : ℕ} (hN : 0 < N) {h z : ℝ} (hh : 0 < h) (hh' : h ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ N*h/2) :
    exp (-z - 6*z/sqrt h) ≤ spanKernel N h z ∧
      spanKernel N h z ≤ 2*exp (-z-z/(2*sqrt h)) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  let x := h-z/N
  have hx : x ∈ Icc (h/2) h := by
    constructor
    · change h/2 ≤ h-z/N
      have := (div_le_iff₀ hn).mpr (show z ≤ h/2*N by linarith)
      linarith
    · exact sub_le_self _ (div_nonneg hz hn.le)
  have hx0 : 0 ≤ x := by linarith [hx.1]
  obtain ⟨hl,hu⟩ := phase_increment hh hh' hx
  have halg : (N:ℝ)*(h-x) = z := by dsimp [x]; field_simp; ring
  have hl' : z/(2*sqrt h) ≤ (N:ℝ)*(phase h - phase x) := by
    calc z/(2*sqrt h) = (N:ℝ)*((h-x)/(2*sqrt h)) := by rw [← mul_div_assoc,halg]
         _ ≤ _ := mul_le_mul_of_nonneg_left hl hn.le
  have hu' : (N:ℝ)*(phase h - phase x) ≤ 6*z/sqrt h := by
    apply (mul_le_mul_of_nonneg_left hu hn.le).trans_eq
    rw [← mul_div_assoc, ← halg]; ring
  change _ ≤ exp (-z)*(spanNumerator N x/spanNumerator N h) ∧ _
  rw [spanNumerator_posSide N hx0, spanNumerator_posSide N hh.le]
  have hc := cosh_ratio (mul_nonneg hn.le (phase_nonneg hx0))
    (mul_le_mul_of_nonneg_left (phase_mono hx0 hx.2) hn.le)
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left hc.1 (exp_pos (-z)).le)
    rw [← exp_add, exp_le_exp]; linarith only [hu']
  · change exp (-z)*(spanNumerator N x/spanNumerator N h) ≤ _
    rw [spanNumerator_posSide N hx0, spanNumerator_posSide N hh.le]
    apply (mul_le_mul_of_nonneg_left hc.2 (exp_pos (-z)).le).trans
    rw [mul_left_comm, ← exp_add]
    gcongr
    linarith only [hl']

/-- Once the argument reaches [−1,1], the oscillatory numerator is bounded
by one; the normalizing cosh retains an exponential in N√h. -/
theorem span_long {N : ℕ} (hN : 0 < N) {h z : ℝ} (hh : 0 < h) (hh' : h ≤ 1)
    (hz : N*h ≤ z) :
    |spanKernel N h z| ≤ 2*exp (-z-N*sqrt h/4) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hroot := sqrt_pos.mpr hh
  have hd : sqrt h/4 ≤ phase h := by
    have inc := (phase_increment hh hh' (x:=h/2) ⟨le_rfl,by linarith⟩).1
    have hleft : (h-h/2)/(2*sqrt h) = sqrt h/4 := by
      apply (div_eq_iff (by positivity)).mpr
      nlinarith [sq_sqrt hh.le]
    rw [hleft] at inc
    linarith only [inc,phase_nonneg (show 0 ≤ h/2 by linarith)]
  have harg : h-z/N ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ hn).mpr (by linarith))
  have hb := spanNumerator_negSide N harg
  rw [spanKernel, abs_mul, abs_div, abs_of_pos (exp_pos _), spanNumerator_posSide N hh.le,
    abs_of_pos (cosh_pos _)]
  have he : exp ((N:ℝ)*phase h) ≤ 2*cosh ((N:ℝ)*phase h) := by
    rw [cosh_eq]; linarith only [exp_pos (-((N:ℝ)*phase h))]
  have hrat : |spanNumerator N (h-z/N)| / cosh ((N:ℝ)*phase h) ≤ 2*exp (-((N:ℝ)*phase h)) := by
    rw [div_le_iff₀ (cosh_pos _), exp_neg]
    have hmul := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (exp_pos ((N:ℝ)*phase h)).le)
    rw [inv_mul_cancel₀ (exp_pos _).ne'] at hmul
    linarith only [hb,hmul]
  apply (mul_le_mul_of_nonneg_left hrat (exp_pos (-z)).le).trans
  rw [mul_left_comm,← exp_add]
  gcongr
  linarith only [mul_le_mul_of_nonneg_left hd hn.le]

/-- Conventions for time intervals between the two explicit estimates. -/
theorem span_intermediate {N : ℕ} (hN : 0 < N) {h z b : ℝ} (hh : 0 < h) (hh' : h ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ (N:ℝ)*h/2) (hz : b ≤ z) (hz' : z ≤ (N:ℝ)*h) :
    0 < spanKernel N h z ∧ spanKernel N h z ≤ 2*exp (-z-b/(2*sqrt h)) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hz0 := hb.trans hz
  have hx : 0 ≤ h-z/N := sub_nonneg.mpr ((div_le_iff₀ hn).mpr (by linarith))
  have hy : h-z/N ≤ h-b/N := by gcongr
  have hden := spanNumerator_posSide N hh.le
  have h0 := spanNumerator_posSide N hx
  constructor
  · rw [spanKernel, h0, hden]; positivity
  · have hmono : spanNumerator N (h-z/N) ≤ spanNumerator N (h-b/N) := by
      rw [h0,spanNumerator_posSide N (hx.trans hy),cosh_le_cosh]
      simpa [abs_of_nonneg (phase_nonneg hx),abs_of_nonneg (phase_nonneg (hx.trans hy))]
        using mul_le_mul_of_nonneg_left (phase_mono hx hy) hn.le
    have hs := (span_short hN hh hh' hb hb').2
    rw [spanKernel, show -b-b/(2*sqrt h) = -b+(-(b/(2*sqrt h))) by ring,
      exp_add, mul_left_comm] at hs
    have hr := (mul_le_mul_iff_right₀ (exp_pos (-b))).mp hs
    rw [spanKernel,show -z-b/(2*sqrt h) = -z+(-(b/(2*sqrt h))) by ring,exp_add,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply le_trans _ hr
    apply div_le_div_of_nonneg_right hmono
    rw [hden]; exact (cosh_pos _).le

private def shift (c : ℝ) (j : ℕ) (p : List (ℕ × ℝ)) :=
  p.map (fun term => (term.1+j,c*term.2))

private def evalTerms (p : List (ℕ × ℝ)) (x : ℝ) : ℝ :=
  (p.map (fun term => term.2*x^term.1)).sum

private def weight (p : List (ℕ × ℝ)) : ℝ := (p.map (fun term => |term.2|)).sum

private theorem eval_shift (p : List (ℕ × ℝ)) (c x : ℝ) (j : ℕ) :
    evalTerms (shift c j p) x = c*x^j*evalTerms p x := by
  induction p with
  | nil => simp [shift, evalTerms]
  | cons a p ih =>
    simp only [shift,List.map_cons,evalTerms,List.sum_cons] at ih ⊢
    rw [ih,pow_add]; ring

private theorem weight_shift (p : List (ℕ × ℝ)) (c : ℝ) (j : ℕ) :
    weight (shift c j p) = |c| * weight p := by
  induction p with
  | nil => simp [shift, weight]
  | cons a p ih =>
    simp only [shift,List.map_cons,weight,List.sum_cons] at ih ⊢
    rw [ih, abs_mul]; ring

private theorem eval_append (p q : List (ℕ × ℝ)) (x : ℝ) :
    evalTerms (p++q) x = evalTerms p x + evalTerms q x := by simp [evalTerms]

private theorem weight_append (p q : List (ℕ × ℝ)) :
    weight (p++q) = weight p + weight q := by simp [weight]

private def expansion (h : ℝ) : ℕ → List (ℕ × ℝ)
  | 0 => [(0,1)]
  | 1 => [(1,2*exp h),(0,-1)]
  | n+2 => shift (4*exp h) 1 (expansion h (n+1)) ++
      shift (-2) 0 (expansion h (n+1)) ++ shift (-1) 0 (expansion h n)

private theorem expansion_eval (h x : ℝ) (N : ℕ) :
    evalTerms (expansion h N) x = (T ℝ N).eval (2*exp h*x-1) := by
  induction N using Nat.twoStepInduction with
  | zero => simp [expansion,evalTerms]
  | one => simp [expansion,evalTerms]; ring
  | more n ih₀ ih₁ =>
    rw [expansion, eval_append, eval_append, eval_shift, eval_shift, eval_shift, ih₀, ih₁]
    push_cast
    rw [T_add_two]
    simp
    ring

private theorem shift_degree {p : List (ℕ × ℝ)} {d : ℕ} (hp : ∀ a ∈ p, a.1 ≤ d)
    (c : ℝ) (j : ℕ) : ∀ a ∈ shift c j p, a.1 ≤ d+j := by
  intro t ht
  unfold shift at ht
  obtain ⟨a,ha,hat⟩ := List.mem_map.mp ht
  subst t
  exact Nat.add_le_add_right (hp a ha) j

private theorem expansion_degree (h : ℝ) (N : ℕ) : ∀ a ∈ expansion h N, a.1 ≤ N := by
  induction N using Nat.twoStepInduction with
  | zero => simp [expansion]
  | one => simp [expansion]
  | more n ih₀ ih₁ =>
    intro a ha
    simp only [expansion,List.mem_append] at ha
    rcases ha with (ha|ha)|ha
    · exact shift_degree ih₁ _ 1 a ha
    · exact (shift_degree ih₁ _ 0 a ha).trans (by omega)
    · exact (shift_degree ih₀ _ 0 a ha).trans (by omega)

private theorem expansion_weight {h : ℝ} (hh : h ≤ 1) (N : ℕ) :
    weight (expansion h N) ≤ (15 : ℝ)^N := by
  have heb := (exp_le_exp.mpr hh).trans exp_one_lt_three.le
  induction N using Nat.twoStepInduction with
  | zero => simp [expansion,weight]
  | one =>
    simp [expansion,weight,abs_of_nonneg (exp_pos _).le]
    linarith
  | more n ih₀ ih₁ =>
    rw [expansion,weight_append,weight_append,weight_shift,weight_shift,weight_shift]
    norm_num [abs_mul, abs_of_pos (exp_pos _)]
    have hpart := mul_le_mul (show 4*exp h ≤ 12 by linarith) ih₁
      (show 0 ≤ weight (expansion h (n+1)) from List.sum_nonneg (fun r hr => by
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr; exact abs_nonneg _)) (by norm_num)
    rw [pow_succ, pow_succ]; rw [pow_succ] at hpart ih₁
    linarith only [hpart,ih₁,ih₀,show 0 ≤ (15:ℝ)^n by positivity]

/-- A finite pole expansion, including normalized coefficient cost and rates
for every summand, even if several terms use the same physical pole. -/
theorem span_poles {N : ℕ} (hN : 0 < N) {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1) :
    ∃ p : List (ℕ × ℝ), (∀ term ∈ p, (1+(term.1:ℝ)/N) ∈ Icc 1 2) ∧
      (p.map (fun term => |term.2|)).sum ≤ (15:ℝ)^N ∧
      ∀ z, spanKernel N h z = (p.map (fun term => term.2*exp (-(1+(term.1:ℝ)/N)*z))).sum := by
  let denom := spanNumerator N h
  have hd : 1 ≤ denom := by dsimp [denom]; rw [spanNumerator_posSide N hh]; exact one_le_cosh _
  let q := expansion h N
  refine ⟨shift denom⁻¹ 0 q, ?_, ?_, ?_⟩
  · intro t ht
    have hj := shift_degree (expansion_degree h N) denom⁻¹ 0 t ht
    have hi : (t.1:ℝ) ≤ N := by exact_mod_cast (by simpa using hj : t.1 ≤ N)
    have hn : (0:ℝ) < N := by exact_mod_cast hN
    exact ⟨le_add_of_nonneg_right (by positivity),by linarith only [(div_le_one hn).mpr hi]⟩
  · change weight _ ≤ _
    rw [weight_shift,abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hd))]
    have hq : 0 ≤ weight q := List.sum_nonneg (fun r hr => by
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr; exact abs_nonneg _)
    exact (mul_le_of_le_one_left hq ((inv_le_one₀ (zero_lt_one.trans_le hd)).mpr hd)).trans
      (expansion_weight hh' N)
  · intro z
    have hrat : spanNumerator N (h-z/N) = evalTerms q (exp (-z/N)) := by
      rw [expansion_eval, spanNumerator, sub_eq_add_neg h, exp_add, neg_div]
      ring_nf
    unfold spanKernel
    rw [hrat]
    change exp (-z) * (evalTerms q (exp (-z/N))/denom) = _
    suffices he : ∀ q : List (ℕ × ℝ),
        exp (-z) * (evalTerms q (exp (-z/N))/denom) =
        ((shift denom⁻¹ 0 q).map (fun term => term.2*exp (-(1+(term.1:ℝ)/N)*z))).sum by exact he q
    intro q'
    induction q' with
    | nil => simp [evalTerms,shift]
    | cons a q ih =>
      simp only [shift,evalTerms,List.map_cons,List.sum_cons,Nat.add_zero] at ih ⊢
      have he : exp (-(1+(a.1:ℝ)/N)*z) = exp (-z)*exp (-z/N)^a.1 := by
        rw [← exp_nat_mul,← exp_add]; congr 1; ring
      rw [he,add_div,mul_add,ih]
      ring

/-- Monomial representation used to expand both physical windows. Duplicate
powers may be kept; the budget is the absolute coefficient sum before
cancellation. -/
def MonomialRepresentation (f : ℝ → ℝ) (degree : ℕ) (budget : ℝ) : Prop :=
  ∃ terms : List (ℕ × ℝ), (∀ p ∈ terms, p.1 ≤ degree) ∧
    (terms.map (fun p => |p.2|)).sum ≤ budget ∧
    ∀ x, (terms.map (fun p => p.2 * x^p.1)).sum = f x

theorem chebyshev_monomials (h : ℝ) (hh : h ≤ 1) (n : ℕ) :
    MonomialRepresentation (fun x => (T ℝ n).eval (2*exp h*x-1)) n (15^n) :=
  ⟨expansion h n, expansion_degree h n, expansion_weight hh n, fun x => expansion_eval h x n⟩

namespace MonomialRepresentation

theorem mono {f : ℝ → ℝ} {d D : ℕ} {b B : ℝ} (F : MonomialRepresentation f d b)
    (hd : d ≤ D) (hb : b ≤ B) : MonomialRepresentation f D B := by
  obtain ⟨p,hp,hw,hv⟩ := F
  exact ⟨p,fun t ht => (hp t ht).trans hd, hw.trans hb,hv⟩

theorem single (c : ℝ) (k : ℕ) :
    MonomialRepresentation (fun x => c*x^k) k |c| :=
  ⟨[(k,c)],by simp,by simp,by simp⟩

theorem scale {f : ℝ → ℝ} {d : ℕ} {b : ℝ} (F : MonomialRepresentation f d b) (c : ℝ) :
    MonomialRepresentation (fun x => c*f x) d (|c| * b) := by
  obtain ⟨p,hp,hw,hv⟩ := F
  refine ⟨shift c 0 p,fun t ht => by simpa using shift_degree hp c 0 t ht, ?_, ?_⟩
  · change weight _ ≤ _
    rw [weight_shift]
    exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
  · intro x
    change evalTerms _ x = _
    simpa [show evalTerms p x = f x from hv x] using eval_shift p c x 0

theorem add {f g : ℝ → ℝ} {d : ℕ} {b c : ℝ} (F : MonomialRepresentation f d b)
    (G : MonomialRepresentation g d c) :
    MonomialRepresentation (fun x => f x+g x) d (b+c) := by
  obtain ⟨p,hp,hw,hv⟩ := F
  obtain ⟨q,hq,hw',hv'⟩ := G
  refine ⟨p++q,fun t ht => (List.mem_append.mp ht).elim (hp t) (hq t),?_,?_⟩
  · exact (weight_append p q).le.trans (add_le_add hw hw')
  · intro x; exact (eval_append p q x).trans (congrArg₂ (·+·) (hv x) (hv' x))

private def product (p q : List (ℕ × ℝ)) := p.flatMap (fun t => shift t.2 t.1 q)

private theorem weight_product (p q : List (ℕ × ℝ)) : weight (product p q) = weight p*weight q := by
  induction p with
  | nil => simp [product,weight]
  | cons a p ih =>
    change weight (shift a.2 a.1 q ++ product p q) = (|a.2| + weight p)*weight q
    rw [weight_append,weight_shift,ih,add_mul]

private theorem eval_product (p q : List (ℕ × ℝ)) (x : ℝ) :
    evalTerms (product p q) x = evalTerms p x*evalTerms q x := by
  induction p with
  | nil => simp [product,evalTerms]
  | cons a p ih =>
    change evalTerms (shift a.2 a.1 q ++ product p q) x = (a.2*x^a.1+evalTerms p x)*_
    rw [eval_append,eval_shift,ih,add_mul]

theorem mul {f g : ℝ → ℝ} {d e : ℕ} {b c : ℝ} (F : MonomialRepresentation f d b)
    (G : MonomialRepresentation g e c) :
    MonomialRepresentation (fun x => f x*g x) (d+e) (b*c) := by
  obtain ⟨p,hp,hw,hv⟩ := F
  obtain ⟨q,hq,hw',hv'⟩ := G
  have nonneg (s : List (ℕ × ℝ)) : 0 ≤ weight s := List.sum_nonneg (fun t ht => by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht; exact abs_nonneg _)
  refine ⟨product p q,?_,?_,?_⟩
  · intro t ht
    obtain ⟨z,hz,ht⟩ := List.mem_flatMap.mp ht
    have := shift_degree hq z.2 z.1 t ht
    have := hp z hz
    omega
  · exact (weight_product p q).le.trans (mul_le_mul hw hw' (nonneg q) ((nonneg p).trans hw))
  · intro x; exact (eval_product p q x).trans (congrArg₂ (·*·) (hv x) (hv' x))

theorem pow {f : ℝ → ℝ} {d : ℕ} {b : ℝ} (F : MonomialRepresentation f d b) (k : ℕ) :
    MonomialRepresentation (fun x => f x^k) (d*k) (b^k) := by
  induction k with
  | zero => simpa using single 1 0
  | succ k ih => simpa only [Nat.mul_succ, pow_succ] using ih.mul F

theorem finsetSum {α : Type} (s : Finset α) (f : α → ℝ → ℝ) (b : α → ℝ) (d : ℕ)
    (h : ∀ i ∈ s, MonomialRepresentation (f i) d (b i)) :
    MonomialRepresentation (fun x => ∑ i ∈ s, f i x) d (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (single 0 0).mono (Nat.zero_le d) le_rfl
  | @insert i s hi ih =>
    simpa [hi] using (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end MonomialRepresentation

theorem spanKernel_continuous (N : ℕ) (h : ℝ) : Continuous (spanKernel N h) := by
  unfold spanKernel spanNumerator
  fun_prop

end PredictiveMemory.CubicExperiment
