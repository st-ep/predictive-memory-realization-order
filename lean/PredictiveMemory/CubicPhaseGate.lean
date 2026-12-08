import PredictiveMemory.CubicBellSpectrum
import PredictiveMemory.BPhysicalPhaseGrowth
import PredictiveMemory.BPhysicalPhaseRate

/-! Bounded polynomial replacements for an individual higher-level gate.
Each phase uses a displacement to the terminal label. A retained parent
gate can bound each of these displacements on a short pass. -/
noncomputable section
open Set Real Finset Polynomial
namespace PredictiveMemory.CubicExperiment.PhaseGate

def wave (x : ℝ) := Complex.exp ((x:ℂ)*Complex.I)

theorem wave_norm (x : ℝ) : ‖wave x‖=1 := Complex.norm_exp_ofReal_mul_I x
theorem wave_re (x : ℝ) : (wave x).re=cos x := Complex.exp_ofReal_mul_I_re x
theorem wave_add (x y : ℝ) : wave (x+y)=wave x*wave y := by simp [wave,add_mul,Complex.exp_add]
theorem wave_sum {n : ℕ} (v : Fin n → ℝ) : wave (∑ j, v j)=∏ j, wave (v j) := by
  simp only [wave,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]

/-- Finite Fourier quadrature followed by one polynomial for each
displacement in each atom. -/
structure Formula (n : ℕ) where
  count : ℕ
  freq : Fin count → ℝ
  mass : Fin count → ℝ
  mass_nonneg : ∀ i, 0 ≤ mass i
  mass_sum : ∑ i, mass i = 1
  weights : Fin n → ℝ
  pol : Fin count → Fin n → ℂ[X]

def Formula.evalC {n : ℕ} (F : Formula n) (shift : ℝ) (x : Fin n → ℝ) : ℂ :=
  ∑ i, (F.mass i:ℂ)*wave (F.freq i*shift)*(∏ j, (F.pol i j).eval (x j:ℂ))

def Formula.eval {n : ℕ} (F : Formula n) (shift : ℝ) (x : Fin n → ℝ) : ℝ := (F.evalC shift x).re

def Formula.argument {n : ℕ} (F : Formula n) (shift : ℝ) (x : Fin n → ℝ) := shift+∑ j, F.weights j*x j

private theorem prod_change {ι : Type*} (s : Finset ι) (f g : ι → ℂ) {E : ℝ}
    (hE : 0 ≤ E) (hf : ∀ i, ‖f i‖ ≤ 2) (hg : ∀ i, ‖g i‖ ≤ 1) (err : ∀ i, ‖f i-g i‖ ≤ E) :
    ‖∏ i ∈ s, f i-∏ i ∈ s, g i‖ ≤ 3^s.card*E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hE
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi]
    have sz : ‖∏ j ∈ s, f j‖ ≤ 3^s.card := by
      rw [norm_prod]; simpa using Finset.prod_le_prod (s:=s) (fun i _ => norm_nonneg (f i)) (fun i _ => (hf i).trans (by norm_num : (2:ℝ) ≤ 3))
    rw [show f i*(∏ j ∈ s,f j)-g i*(∏ j ∈ s,g j)=(f i-g i)*(∏ j ∈ s,f j)+g i*((∏ j ∈ s,f j)-∏ j ∈ s,g j) by ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul]
    have h := add_le_add (mul_le_mul (err i) sz (norm_nonneg _) hE)
      (mul_le_mul (hg i) ih (norm_nonneg _) zero_le_one)
    apply h.trans; rw [pow_succ]; nlinarith only [mul_nonneg (by positivity : (0:ℝ) ≤ 3^s.card) hE]

theorem Formula.short_error {n : ℕ} (F : Formula n) (x : Fin n → ℝ) (shift : ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hb : ∀ i j, ‖(F.pol i j).eval (x j:ℂ)‖ ≤ 2)
    (err : ∀ i j, ‖(F.pol i j).eval (x j:ℂ)-wave ((F.freq i*F.weights j)*x j)‖ ≤ E) :
    |F.eval shift x-∑ i, F.mass i*cos (F.freq i*(F.argument shift x))| ≤ 3^n*E := by
  let z := fun i => wave (F.freq i*shift)
  let f := fun i j => (F.pol i j).eval (x j:ℂ)
  let g := fun i j => wave ((F.freq i*F.weights j)*x j)
  have id (i) : wave (F.freq i*(F.argument shift x)) = z i*∏ j, g i j := by
    rw [Formula.argument,mul_add,wave_add,mul_sum,wave_sum]
    simp only [g,z,mul_assoc]
  let Q := ∑ i, (F.mass i:ℂ)*wave (F.freq i*(F.argument shift x))
  have ReQ : Q.re=∑ i, F.mass i*cos (F.freq i*(F.argument shift x)) := by simp [Q,Complex.re_sum,Complex.mul_re,wave_re]
  rw [Formula.eval,← ReQ,← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  dsimp only [Formula.evalC,Q]
  rw [← sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ i, F.mass i*(3^n*E) := by
          apply sum_le_sum
          intro i _
          rw [id]
          change ‖(F.mass i:ℂ)*z i*(∏ j, f i j)-(F.mass i:ℂ)*(z i*(∏ j, g i j))‖ ≤ _
          rw [← mul_assoc,← mul_sub,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (F.mass_nonneg i),wave_norm,mul_one]
          apply mul_le_mul_of_nonneg_left _ (F.mass_nonneg i)
          simpa only [card_univ,Fintype.card_fin] using prod_change Finset.univ (f i) (g i) hE (hb i) (fun j => (wave_norm _).le) (err i)
       _ = _ := by rw [← sum_mul,F.mass_sum,one_mul]

theorem Formula.abs_eval {n : ℕ} (F : Formula n) (x : Fin n → ℝ) (shift : ℝ)
    (B : Fin n → ℝ) (hb : ∀ i j, ‖(F.pol i j).eval (x j:ℂ)‖ ≤ B j) :
    |F.eval shift x| ≤ ∏ j,B j := by
  apply (Complex.abs_re_le_norm _).trans ((norm_sum_le ..).trans ?_)
  calc _ ≤ ∑ i, F.mass i*(∏ j, B j) := by
          apply sum_le_sum
          intro i _
          simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (F.mass_nonneg i),wave_norm,mul_one,norm_prod]
          apply mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hb i j)) (F.mass_nonneg i)
       _ = _ := by rw [← sum_mul,F.mass_sum,one_mul]

/-- The formula, nodes and all its polynomials are fixed before the state
variables. Both the degree bound and the far-negative growth follow from
these very same polynomials. -/
theorem exists_formula {β c : ℝ} (hc : 0 < c) {n : ℕ}
    (v : Fin n → ℝ) {a b ρ C A : ℝ} (hb : 0 < b) (ha : b < a) (hρ : 0 < ρ)
    (hC : 0 < C) (hv : ∀ j, |v j| ≤ C) (hA : 0 < A) :
    ∀ᶠ N : ℝ in Filter.atTop, ∀ m : ℕ, (∑ j ∈ range m, SpatialBell.radius c β j ≤ 1/4) → ∀ δ : ℝ, 0 < δ → ∃ F : Formula n, F.weights=v ∧
      (∀ y, |SpatialBell.value c β m (N^a*y)-∑ i,F.mass i*cos (F.freq i*y)| ≤ |N^a*y| * δ) ∧
      (∀ i j, ((F.pol i j).natDegree:ℝ) ≤ N^(a-b/2+ρ)) ∧
      (∀ i j, ∀ x ∈ Icc (0:ℝ) 8, ‖(F.pol i j).eval (x:ℂ)‖ ≤ 2) ∧
      ∀ i j, ∀ x ∈ Icc (0:ℝ) (C*(log N)^8*N^(-b)),
        ‖(F.pol i j).eval (x:ℂ)-wave ((F.freq i*v j)*x)‖ ≤ N^(-A) := by
  filter_upwards [BPhysical.PhaseWindow.eventually_phase hb ha hρ (by norm_num : 0 < (8:ℝ)) hC hA,Filter.eventually_ge_atTop (1:ℝ)] with N hp hn m small δ hδ
  obtain ⟨j,z,w,hz,hw,hs,hq⟩ := SpatialBell.finite_spectrum hc m small hδ
  let f := fun i => z i*N^a
  have amp (i t) : |f i*v t| ≤ C*N^a := by
    have np : 0 ≤ N^a := rpow_nonneg (by linarith) _
    have bf : |f i| ≤ N^a := by
      rw [show |f i|=|z i| * N^a by dsimp only [f]; rw [abs_mul,abs_of_nonneg np]]
      exact mul_le_of_le_one_left np ((hz i).trans (by norm_num))
    rw [abs_mul]
    exact (mul_le_mul bf (hv t) (abs_nonneg _) np).trans_eq (by ring)
  choose P hD hP hE using fun i t => hp (f i*v t) (amp i t)
  let F : Formula n := ⟨j+1,f,w,hw,hs,v,P⟩
  refine ⟨F,rfl,fun y => ?_,hD,hP,?_⟩
  · simpa only [F,f,mul_assoc,mul_comm,mul_left_comm] using hq (N^a*y)
  · intro i t x hx
    have h := hE i t x hx
    change ‖(P i t).eval (x:ℂ)-wave ((f i*v t)*x)‖ ≤ _
    rw [show wave ((f i*v t)*x)=Complex.exp (Complex.I*(f i*v t)*x) by unfold wave; push_cast; congr 1; ring]
    simpa only [Complex.ofReal_mul] using h

end PredictiveMemory.CubicExperiment.PhaseGate
