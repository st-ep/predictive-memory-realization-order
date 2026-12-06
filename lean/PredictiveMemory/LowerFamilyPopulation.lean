import PredictiveMemory.LowerFamilyFlow

/-! The normalized finite physical population indexed by all sign patterns. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped NNReal BigOperators
namespace PredictiveMemory.LowerFamily

private theorem ac_sum {n : ℕ} (X : Fin n → ℝ → ℝ) {a b : ℝ}
    (h : ∀ i, AbsolutelyContinuousOnInterval (X i) a b) (S : Finset (Fin n)) :
    AbsolutelyContinuousOnInterval (fun s => ∑ i ∈ S, X i s) a b := by
  induction S using Finset.induction_on with
  | empty => simpa using (LipschitzWith.const (0:ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval (a:=a) (b:=b)
  | @insert i S hi ih => simpa [Finset.sum_insert hi] using (h i).fun_add ih

theorem law_contracts {n k : ℕ} (hk : 0<k) (ξ : Units n k) (u : Input 1)
    (x y : ℝ → State (n+1)) (s t : ℝ≥0) (hst : s ≤ t) (hx₀ : x 0 ∈ cube _) (hy₀ : y 0 ∈ cube _)
    (hx : SolvesThrough (law ξ).field u x t) (hy : SolvesThrough (law ξ).field u y t) :
    euclideanDist (x t) (y t) ≤ exp (-((t:ℝ)-s)/2)*euclideanDist (x s) (y s) := by
  choose X aX eX dX using fun i => Bilinear.coordinate_primitive hx i
  choose Y aY eY dY using fun i => Bilinear.coordinate_primitive hy i
  let d := fun (i : Fin (n+1)) (b : ℝ) => X i b - Y i b
  let E := fun b => exp b * ∑ i, (d i b)^2
  have hsub : uIcc (s:ℝ) t ⊆ uIcc 0 t := by
    rw [uIcc_of_le (show (s:ℝ) ≤ t from hst), uIcc_of_le (show (0:ℝ) ≤ t from t.2)]
    exact Icc_subset_Icc_left s.2
  have aD (i : Fin (n+1)) : AbsolutelyContinuousOnInterval (d i) s t := ((aX i).sub (aY i)).mono hsub
  have aE : AbsolutelyContinuousOnInterval E s t := by
    obtain ⟨K,hK⟩ := (Real.contDiff_exp (n:=1)).contDiffOn.exists_lipschitzOnWith (by norm_num)
      (convex_Icc (min (s:ℝ) t) (max (s:ℝ) t)) isCompact_Icc
    exact hK.absolutelyContinuousOnInterval.fun_mul (ac_sum (fun i b => (d i b)^2)
      (fun i => by simpa only [sq] using (aD i).fun_mul (aD i)) _)
  have cubes (b : ℝ) (hb : b ∈ Icc (0:ℝ) t) : x b ∈ cube _ ∧ y b ∈ cube _ := by
    exact ⟨law_invariant hk ξ u x ⟨b,hb.1⟩ hx₀ (fun r hr => hx r ⟨hr.1,hr.2.trans hb.2⟩),
      law_invariant hk ξ u y ⟨b,hb.1⟩ hy₀ (fun r hr => hy r ⟨hr.1,hr.2.trans hb.2⟩)⟩
  have hd : ∀ᵐ b : ℝ, b ∈ uIoc (s:ℝ) t → deriv E b ≤ 0 := by
    filter_upwards [ae_all_iff.mpr dX,ae_all_iff.mpr dY] with b hX hY hb
    have hb' : b ∈ Icc (0:ℝ) t := by
      rw [uIoc_of_le (show (s:ℝ) ≤ t from hst)] at hb; exact ⟨s.2.trans hb.1.le,hb.2⟩
    let ds := fun i => (law ξ).field (x b) ((inputRep u).val b) i - (law ξ).field (y b) ((inputRep u).val b) i
    have hder (i : Fin (n+1)) : HasDerivAt (fun v => (d i v)^2) (2*(d i b*ds i)) b := by
      convert (((hX i hb').sub (hY i hb')).pow 2) using 1; simp [d,ds]; ring
    have he := (Real.hasDerivAt_exp b).mul (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hder i))
    change deriv (exp * (fun a => ∑ i, (d i a)^2)) b ≤ 0
    rw [he.deriv,← Finset.mul_sum,← mul_add]
    apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    have hh := law_dissipative hk ξ (cubes b hb').1 (cubes b hb').2 ((inputRep u).val b)
    simp only [d,eX _ _ hb',eY _ _ hb',ds]; linarith [Finset.sum_nonneg (fun i (_ : i∈Finset.univ) => sq_nonneg (x b i-y b i))]
  have hle : E t ≤ E s := by
    have hi : ∫ b in (s:ℝ)..(t:ℝ), deriv E b ≤ 0 := by
      rw [intervalIntegral.integral_of_le (show (s:ℝ) ≤ t from hst)]; apply integral_nonpos_of_ae
      apply (ae_restrict_iff' measurableSet_Ioc).mpr; simpa [uIoc_of_le (show (s:ℝ) ≤ t from hst)] using hd
    linarith [aE.integral_deriv_eq_sub]
  have es (b : ℝ) (hb : b ∈ Icc (0:ℝ) t) : E b = exp b * euclideanDist (x b) (y b)^2 := by
    unfold euclideanDist; rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
    simp [E,d,eX _ _ hb,eY _ _ hb]
  rw [es (t:ℝ) ⟨t.coe_nonneg,le_rfl⟩, es (s:ℝ) ⟨s.coe_nonneg,hst⟩] at hle
  have hfactor : exp (-((t:ℝ)-s)/2)^2 * exp (t:ℝ) = exp (s:ℝ) := by
    rw [sq,← exp_add,← exp_add]; congr 1; ring
  have hsquare : euclideanDist (x t) (y t)^2 ≤ (exp (-((t:ℝ)-s)/2)*euclideanDist (x s) (y s))^2 := by
    apply le_of_mul_le_mul_left (a:=exp (t:ℝ)) _ (exp_pos _); rw [mul_pow]
    calc
      _ ≤ exp (s:ℝ) * euclideanDist (x s) (y s)^2 := hle
      _ = _ := by rw [← hfactor]; ring
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (exp_pos _).le (Real.sqrt_nonneg _))).mp hsquare

def unit {n k : ℕ} (hk : 0<k) (ξ : Units n k) : NormalizedUnit (n+1) 1 where
  toUnitLaw := law ξ
  drift_holo := (law_holomorphic hk ξ).1
  actuator_holo := fun j => by have hj : j=0 := Subsingleton.elim ..; subst j; exact (law_holomorphic hk ξ).2.1
  readout_holo := (law_holomorphic hk ξ).2.2
  drift_rest := by ext i; simp [law]
  readout_rest := rfl
  trajectory z hz u := (law_paths hk ξ z hz u).choose
  initial z hz u := (law_paths hk ξ z hz u).choose_spec.1
  solves z hz u := (law_paths hk ξ z hz u).choose_spec.2
  invariant := law_invariant hk ξ
  contracts := law_contracts hk ξ

def population (n k : ℕ) (hk : 0<k) : Ensemble (n+1) 1 where
  population := Fintype.card (Units n k)
  unit i := unit hk ((Fintype.equivFin _).symm i)
  weight _ := (Fintype.card (Units n k) : ℝ)⁻¹
  weight_pos _ := by positivity
  weight_sum := by simp

theorem population_card (n k : ℕ) (hk : 0<k) : (population n k hk).population = 2^(Fintype.card (Index n k)) :=
  sign_count _

end PredictiveMemory.LowerFamily
