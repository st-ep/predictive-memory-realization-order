import PredictiveMemory.CubicSeparatedFactors
import PredictiveMemory.CubicPhaseTree

noncomputable section
open Real Finset Polynomial
namespace PredictiveMemory.CubicExperiment.Separated
open BPhysical
variable {ι : Type} [Fintype ι]

def ComplexRep (f : (ι → State 2) → ℂ) (W : ℝ) :=
  Represents (fun x => (f x).re) W ∧ Represents (fun x => (f x).im) W

theorem complex_const (z : ℂ) : ComplexRep (ι:=ι) (fun _ => z) ‖z‖ :=
  ⟨(constant z.re).mono (Complex.abs_re_le_norm z),(constant z.im).mono (Complex.abs_im_le_norm z)⟩

theorem complex_product {f g : (ι → State 2) → ℂ} {A B : ℝ} (h : ComplexRep f A) (k : ComplexRep g B) :
    ComplexRep (fun x => f x*g x) (2*A*B) := by
  have minus := scale (-1) (product h.2 k.2)
  have real := add (product h.1 k.1) minus
  have imag := add (product h.1 k.2) (product h.2 k.1)
  rw [show 2*A*B=A*B+A*B by ring]
  exact ⟨by simpa [Complex.mul_re,sub_eq_add_neg] using real,by simpa [Complex.mul_im] using imag⟩

theorem complex_finite_product {J : Type} (s : Finset J) (f : J → (ι → State 2) → ℂ)
    (W : J → ℝ) (h : ∀ i ∈ s, ComplexRep (f i) (W i)) :
    ComplexRep (fun x => ∏ j ∈ s,f j x) (2^s.card * ∏ j ∈ s,W j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (complex_const (ι:=ι) 1)
  | @insert a s ha ih =>
    have mul := complex_product (h a (mem_insert_self a s)) (ih fun j hj => h j (mem_insert_of_mem hj))
    simpa only [prod_insert ha,card_insert_of_notMem ha,pow_succ,mul_assoc,mul_comm,mul_left_comm] using mul

theorem complex_sum {J : Type} [Fintype J] {f : J → (ι → State 2) → ℂ} {W : J → ℝ}
    (t : J → ℝ) (h : ∀ j, ComplexRep (f j) (W j)) :
    ComplexRep (fun x => ∑ j,(t j:ℂ)*f j x) (∑ j, |t j| * W j) := by
  exact ⟨by simpa [Complex.re_sum,Complex.mul_re] using sum t (fun j => (h j).1),
    by simpa [Complex.im_sum,Complex.mul_im] using sum t (fun j => (h j).2)⟩

theorem complex_polynomial {f : (ι → State 2) → ℝ} {B : ℝ} (hB : 1 ≤ B) (h : Represents f B)
    (P : ℂ[X]) {d : ℕ} (hd : 1 ≤ d) (hPd : P.natDegree ≤ d)
    (bd : ∀ x ∈ Set.Icc (0:ℝ) 8, ‖P.eval (x:ℂ)‖ ≤ 2) :
    ComplexRep (fun x => P.eval (f x:ℂ)) (2*(32*exp 1 * B)^d) := by
  let n := d+1
  let term := fun (j : Fin n) (x : ι → State 2) => P.coeff j*(f x:ℂ)^j.val
  have id (x) : P.eval (f x:ℂ) = ∑ j : Fin n,term j x := by
    dsimp only [term]
    rw [Fin.sum_univ_eq_sum_range (fun j => P.coeff j*(f x:ℂ)^j) n]
    exact eval_eq_sum_range' (p:=P) (n:=d+1) (by omega) (f x:ℂ)
  have r (j : Fin n) : Represents (fun x => (term j x).re) (‖P.coeff j‖* B^d) := by
    have red (x) : (term j x).re = (P.coeff j).re*f x^j.val := by
      simp only [term,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    simp only [red]
    exact (scale _ (power h j.val)).mono (mul_le_mul (Complex.abs_re_le_norm _) (pow_le_pow_right₀ hB (by dsimp [n] at j; omega))
      (pow_nonneg (zero_le_one.trans hB) _) (norm_nonneg _))
  have im (j : Fin n) : Represents (fun x => (term j x).im) (‖P.coeff j‖* B^d) := by
    have red (x) : (term j x).im = (P.coeff j).im*f x^j.val := by
      simp only [term,← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
    simp only [red]
    exact (scale _ (power h j.val)).mono (mul_le_mul (Complex.abs_im_le_norm _) (pow_le_pow_right₀ hB (by dsimp [n] at j; omega))
      (pow_nonneg (zero_le_one.trans hB) _) (norm_nonneg _))
  have coef := PhaseGrowth.coefficient_sum (by norm_num : 0 < (8:ℝ)) (by norm_num : 0 ≤ (2:ℝ)) P hd hPd bd
  norm_num only [min_eq_right (by norm_num : (1:ℝ) ≤ 8),div_one] at coef
  have cost : (∑ j : Fin n, ‖P.coeff j‖* B^d) ≤ 2*(32*exp 1 * B)^d := by
    rw [← sum_mul,Fin.sum_univ_eq_sum_range (fun j => ‖P.coeff j‖) n,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right coef (pow_nonneg (zero_le_one.trans hB) _)
  constructor
  · have z := sum (fun _ => 1) r
    simp only [abs_one,one_mul] at z
    simpa only [id,Complex.re_sum] using z.mono cost
  · have z := sum (fun _ => 1) im
    simp only [abs_one,one_mul] at z
    simpa only [id,Complex.im_sum] using z.mono cost

/-- Every real part of a signed spatial Fourier gate has a separated
expansion. Normalized quadrature masses remove any dependence on the
number of nodes from its coefficient budget. -/
theorem formula {n : ℕ} (F : PhaseGate.Formula n) (disp : Fin n → (ι → State 2) → ℝ)
    (shift : ℝ) {B : ℝ} (hB : 1 ≤ B) (h : ∀ j, Represents (disp j) B) {d : ℕ} (hd : 1 ≤ d)
    (deg : ∀ i j, (F.pol i j).natDegree ≤ d)
    (bd : ∀ i j, ∀ z ∈ Set.Icc (0:ℝ) 8, ‖(F.pol i j).eval (z:ℂ)‖ ≤ 2) :
    Represents (fun x => F.eval shift (fun j => disp j x)) (2*(2^n * (2*(32*exp 1 * B)^d)^n)) := by
  let G := 2*(32*exp 1 * B)^d
  have hh (i : Fin F.count) := complex_finite_product univ
    (fun j x => (F.pol i j).eval (disp j x:ℂ)) (fun _ => G)
    (fun j _ => complex_polynomial hB (h j) _ hd (deg i j) (bd i j))
  have hnode (i : Fin F.count) := (complex_product (complex_const (ι:=ι) (PhaseGate.wave (F.freq i*shift))) (hh i)).1
  have all := sum F.mass hnode
  simp only [PhaseGate.wave_norm,prod_const,card_univ,Fintype.card_fin,mul_one,
    abs_of_nonneg (F.mass_nonneg _),← sum_mul,F.mass_sum,one_mul] at all
  simpa only [PhaseGate.Formula.eval,PhaseGate.Formula.evalC,Complex.re_sum,mul_assoc,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,G] using all

end PredictiveMemory.CubicExperiment.Separated
