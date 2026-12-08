import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! Quantitative sampling on symmetric real exponential nodes for the
differentiated return factor in Appendix H. -/

namespace PredictiveMemory.BPhysical.SignedSampling
open Real
noncomputable section

/-- Even derivative coefficients of the odd inverse series for `sinh`. -/
def b : ℕ → ℝ
  | 0 => 1
  | d+1 => -((2*(d:ℝ)+1)/(2*d+2)) * b d

theorem abs_b (d : ℕ) : |b d| ≤ 1 := by
  induction d with
  | zero => simp [b]
  | succ d ih =>
    rw [b, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (2*(d:ℝ)+1)/(2*d+2))]
    apply mul_le_one₀ _ (abs_nonneg _) ih
    exact (div_le_one (by positivity)).2 (by linarith)

def approx : ℕ → ℝ → ℝ
  | 0, x => sinh x
  | d+1, x => approx d x + b (d+1) / (2*(d:ℝ)+3) * sinh x ^ (2*d+3)

def slope : ℕ → ℝ → ℝ
  | 0, x => cosh x
  | d+1, x => slope d x + b (d+1) * (sinh x ^ (2*d+2) * cosh x)

theorem approx_deriv (d : ℕ) (x : ℝ) :
    HasDerivAt (approx d) (slope d x) x := by
  induction d with
  | zero => exact hasDerivAt_sinh x
  | succ d ih =>
    dsimp only [approx, slope]
    have h := ih.add (((hasDerivAt_sinh x).pow (2*d+3)).const_mul (b (d+1)/(2*(d:ℝ)+3)))
    convert h using 1
    push_cast
    field_simp

/-- Cancellation of all the interior powers in the second derivative. -/
theorem slope_deriv (d : ℕ) (x : ℝ) :
    HasDerivAt (slope d) ((2*(d:ℝ)+1)*b d*sinh x^(2*d+1)) x := by
  induction d with
  | zero => simpa [slope,b] using hasDerivAt_cosh x
  | succ d ih =>
    dsimp only [slope]
    have h := ih.add (((((hasDerivAt_sinh x).pow (2*d+2)).mul (hasDerivAt_cosh x))).const_mul (b (d+1)))
    convert h using 1
    push_cast
    simp only [Pi.pow_apply] at *
    change _ = _ + b (d+1) * ((2*(d:ℝ)+2) * sinh x^(2*d+1) * cosh x * cosh x + _)
    rw [show (2*(d:ℝ)+2)*sinh x^(2*d+1)*cosh x*cosh x =
      (2*(d:ℝ)+2)*sinh x^(2*d+1)*(sinh x^2+1) by rw [← cosh_sq]; ring]
    rw [show 2*(d+1)+1 = (2*d+1)+2 by omega, pow_add,
      show 2*d+2 = (2*d+1)+1 by omega, pow_succ, b]
    field_simp
    ring

@[simp] theorem approx_zero (d : ℕ) : approx d 0 = 0 := by
  induction d with | zero => simp [approx] | succ d ih => simp [approx,ih]

@[simp] theorem slope_zero (d : ℕ) : slope d 0 = 1 := by
  induction d with | zero => simp [slope] | succ d ih => simp [slope,ih]

private theorem sinh_bound {y : ℝ} (hy : |y| ≤ log (3/2)) : |sinh y| ≤ 1/2 := by
  rw [abs_sinh]
  have h := exp_le_exp.mpr hy
  rw [exp_log (by norm_num), ← cosh_add_sinh] at h
  linarith [one_le_cosh |y|]

/-- The error on a fixed neighborhood of zero decays geometrically in the
truncation degree. The signed measure realizing this approximation is polynomially bounded. -/
theorem error (d : ℕ) (x : ℝ) (hx : |x| ≤ log (3/2)) :
    |approx d x - x| ≤ (2*(d:ℝ)+1) * (1/2:ℝ)^(2*d+1) * |x|^2 := by
  let C := (2*(d:ℝ)+1) * (1/2:ℝ)^(2*d+1)
  let s := Set.Icc (-|x|) |x|
  have hzero : 0 ∈ s := ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
  have hxmem : x ∈ s := abs_le.mp le_rfl
  have hd : ∀ y ∈ s, ‖(2*(d:ℝ)+1)*b d*sinh y^(2*d+1)‖ ≤ C := by
    intro y hy
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ 2*(d:ℝ)+1)]
    calc
      _ ≤ ((2*(d:ℝ)+1)*1) * (1/2:ℝ)^(2*d+1) := by
        gcongr
        · exact abs_b d
        · exact sinh_bound ((abs_le.mpr hy).trans hx)
      _ = _ := by simp [C]
  have hslope (y : ℝ) (hy : y ∈ s) : ‖slope d y - 1‖ ≤ C*|x| := by
    have h := (convex_Icc (-|x|) |x|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (slope_deriv d z).hasDerivWithinAt) hd hzero hy
    simp only [slope_zero,sub_zero,Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hy) (by dsimp [C]; positivity))
  have h := (convex_Icc (-|x|) |x|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => ((approx_deriv d z).sub (hasDerivAt_id z)).hasDerivWithinAt) hslope hzero hxmem
  simpa [C,pow_two,mul_assoc] using h

/-- Each pair is a real weight and a real exponential frequency. -/
abbrev Rule := List (ℝ × ℝ)

def eval (q : Rule) (x : ℝ) : ℝ := (q.map fun a => a.1 * exp (a.2*x)).sum
def mass (q : Rule) : ℝ := (q.map fun a => |a.1|).sum
def bounded (q : Rule) (radius : ℝ) : Prop := ∀ a ∈ q, |a.2| ≤ radius

def transform (q : Rule) (c r a : ℝ) : Rule := q.map fun p => (c*p.1,r*p.2+a)

theorem eval_transform (q : Rule) (c r a x : ℝ) :
    eval (transform q c r a) x = c * exp (a*x) * eval q (r*x) := by
  induction q with
  | nil => simp [eval,transform]
  | cons p q ih =>
    simp only [transform,List.map_cons,eval,List.sum_cons] at ih ⊢
    rw [ih,add_mul,exp_add]
    ring_nf

theorem mass_transform (q : Rule) (c r a : ℝ) :
    mass (transform q c r a) = |c| * mass q := by
  induction q with
  | nil => simp [mass,transform]
  | cons p q ih =>
    simp only [transform,List.map_cons,mass,List.sum_cons] at ih ⊢
    rw [ih,abs_mul,mul_add]

theorem bound_transform {q : Rule} {R : ℝ} (hq : bounded q R) (c r a : ℝ) :
    bounded (transform q c r a) (|r| * R + |a|) := by
  intro pair hpair
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hpair
  exact (abs_add_le _ _).trans (by rw [abs_mul]; gcongr; exact hq p hp)

theorem bound_mono {q : Rule} {r s : ℝ} (hq : bounded q r) (h : r ≤ s) : bounded q s :=
  fun a ha => (hq a ha).trans h

theorem bound_append {q p : Rule} {r : ℝ} (hq : bounded q r) (hp : bounded p r) :
    bounded (q ++ p) r := by
  intro a ha
  rcases List.mem_append.mp ha with h|h
  · exact hq _ h
  · exact hp _ h

/-- Expanding a power of the hyperbolic sine uses only signed shifts by
one. Its absolute weight sum stays one at every power. -/
def powerRule : ℕ → Rule
  | 0 => [(1,0)]
  | k+1 => transform (powerRule k) (1/2) 1 1 ++ transform (powerRule k) (-1/2) 1 (-1)

theorem power_eval (k : ℕ) (x : ℝ) : eval (powerRule k) x = sinh x ^ k := by
  induction k with
  | zero => simp [powerRule,eval]
  | succ k ih =>
    rw [powerRule,show ∀ (p q : Rule), eval (p++q) x = eval p x + eval q x by
      simp [eval],eval_transform,eval_transform,one_mul,neg_one_mul,ih,pow_succ,Real.sinh_eq]
    ring

theorem power_mass (k : ℕ) : mass (powerRule k) = 1 := by
  induction k with
  | zero => simp [powerRule,mass]
  | succ k ih =>
    rw [powerRule,show ∀ (p q : Rule), mass (p++q) = mass p + mass q by
      simp [mass],mass_transform,mass_transform,ih]
    norm_num

theorem power_bounded (k : ℕ) : bounded (powerRule k) k := by
  induction k with
  | zero => simp [powerRule,bounded]
  | succ k ih =>
    apply bound_append
    · simpa using bound_transform ih (1/2) 1 1
    · simpa using bound_transform ih (-1/2) 1 (-1)

def approxRule : ℕ → Rule
  | 0 => powerRule 1
  | d+1 => approxRule d ++ transform (powerRule (2*d+3)) (b (d+1)/(2*(d:ℝ)+3)) 1 0

theorem approx_eval (d : ℕ) (x : ℝ) : eval (approxRule d) x = approx d x := by
  induction d with
  | zero => simp [approxRule,approx,power_eval]
  | succ d ih =>
    rw [approxRule,show ∀ (p q : Rule), eval (p++q) x = eval p x + eval q x by
      simp [eval],ih,eval_transform]
    simp [approx,power_eval]

theorem approx_mass (d : ℕ) : mass (approxRule d) ≤ (d:ℝ)+1 := by
  induction d with
  | zero => simp [approxRule,power_mass]
  | succ d ih =>
    rw [approxRule,show ∀ (p q : Rule), mass (p++q) = mass p + mass q by
      simp [mass],mass_transform,power_mass,abs_div,abs_of_pos (by positivity : 0 < 2*(d:ℝ)+3)]
    have h : |b (d+1)| / (2*(d:ℝ)+3) ≤ 1 :=
      (div_le_one (by positivity)).mpr ((abs_b _).trans (by linarith))
    push_cast
    linarith

theorem approx_bounded (d : ℕ) : bounded (approxRule d) (2*(d:ℝ)+1) := by
  induction d with
  | zero => simpa [approxRule] using power_bounded 1
  | succ d ih =>
    apply bound_append
    · apply bound_mono ih
      push_cast
      linarith
    · have h := bound_transform (power_bounded (2*d+3)) (b (d+1)/(2*(d:ℝ)+3)) 1 0
      apply bound_mono h
      push_cast
      simp
      ring_nf
      rfl

/-- One finite signed sampling formula works for all real span integrals.
Its rescaled real nodes lie in the unit interval in absolute value. -/
theorem exists_sampling (d : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ q : Rule, bounded q 1 ∧ mass q ≤ ((d:ℝ)+1)*(2*d+1)/σ ∧
      ∀ I : ℝ, |σ*I/(2*d+1)| ≤ log (3/2) →
        |eval q (σ*I) - I| ≤ ((2*(d:ℝ)+1)^2/σ) * (1/2:ℝ)^(2*d+1) * |σ*I/(2*d+1)|^2 := by
  let D := 2*(d:ℝ)+1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨transform (approxRule d) (D/σ) (1/D) 0,?_,?_,?_⟩
  · have h := bound_transform (approx_bounded d) (D/σ) (1/D) 0
    apply bound_mono h
    change |1/D| * D + |0| ≤ 1
    rw [abs_of_pos (by positivity : 0 < 1/D),abs_zero,add_zero,one_div,inv_mul_cancel₀ hD.ne']
  · rw [mass_transform,abs_of_pos (div_pos hD hσ)]
    calc
      _ ≤ D/σ*((d:ℝ)+1) := mul_le_mul_of_nonneg_left (approx_mass d) (div_pos hD hσ).le
      _ = _ := by dsimp [D]; ring
  · intro I hI
    have e := error d (σ*I/D) hI
    rw [eval_transform,zero_mul,exp_zero,mul_one,show 1/D * (σ*I) = σ*I/D by ring,approx_eval,
      show D/σ*approx d (σ*I/D) - I = D/σ * (approx d (σ*I/D) - σ*I/D) by
        field_simp,abs_mul,abs_of_pos (div_pos hD hσ)]
    calc
      _ ≤ D/σ * ((2*(d:ℝ)+1) * (1/2:ℝ)^(2*d+1) * |σ*I/D|^2) :=
        mul_le_mul_of_nonneg_left e (div_pos hD hσ).le
      _ = _ := by dsimp [D]; ring

/-- With `d = N^4`, this gives an error at most `2^(-N^4)` uniformly over
`|I| ≤ N²` and `0 < σ ≤ 1`. The total sampling mass is quadratic in
`d` times the reciprocal of the allowed modulation. -/
theorem exists_sampling_bounded {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1) :
    ∃ q : Rule, bounded q 1 ∧ mass q ≤ ((d:ℝ)+1)*(2*d+1)/σ ∧
      ∀ I : ℝ, I^2 ≤ d → |eval q (σ*I) - I| ≤ (1/2:ℝ)^d := by
  obtain ⟨q,hn,hw,he⟩ := exists_sampling d hσ
  refine ⟨q,hn,hw,?_⟩
  intro I hI
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hD : 0 < 2*(d:ℝ)+1 := by positivity
  have hi : 3*|I| ≤ 2*(d:ℝ)+1 := by
    by_cases h : |I| ≤ 1
    · linarith
    · nlinarith [mul_nonneg (by linarith : 0 ≤ 2*|I|-1) (by linarith : 0 ≤ |I|-1),sq_abs I]
  have domain : |σ*I/(2*(d:ℝ)+1)| ≤ log (3/2) := by
    rw [abs_div,abs_of_pos hD,abs_mul,abs_of_pos hσ]
    apply le_trans (b := 1/3)
    · apply (div_le_iff₀ hD).mpr
      nlinarith [mul_le_mul_of_nonneg_right hσ' (abs_nonneg I)]
    · convert one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<3/2) using 1
      norm_num
  apply (he I domain).trans
  have hc : σ*I^2 ≤ d := (mul_le_of_le_one_left (sq_nonneg _) hσ').trans hI
  have hp : (d:ℝ) ≤ (2:ℝ)^d := by exact_mod_cast (Nat.lt_two_pow_self (n:=d)).le
  calc
    _ = σ*I^2*(1/2:ℝ)^(2*d+1) := by rw [sq_abs]; field_simp
    _ ≤ (2:ℝ)^d * (1/2:ℝ)^(2*d+1) := by gcongr; exact hc.trans hp
    _ ≤ (1/2:ℝ)^d := by
      rw [show 2*d+1 = d + d + 1 by omega,pow_add,pow_add,pow_one,
        ← mul_assoc,← mul_assoc,← mul_pow]
      norm_num

end
end PredictiveMemory.BPhysical.SignedSampling
