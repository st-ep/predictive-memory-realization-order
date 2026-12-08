import PredictiveMemory.LowerFamilyFlow
import PredictiveMemory.FiniteOrders

/-! The physical hypotheses for one eight-state summand. The two address
coordinates have constant actuator biases. The two filters and four registers
can use arbitrary sufficiently small real holomorphic drift and actuator
perturbations. Only the perturbations are clipped off the physical cube. -/

noncomputable section
open Set Real MeasureTheory Filter
open scoped BigOperators NNReal
namespace PredictiveMemory.BPhysical

/-- After rescaling a summand, `f i / 8192` and `g i / 8192` are its drift
and actuator perturbations. The paper permits their tube bounds to be made
arbitrarily small. The explicit constant also controls their real Lipschitz
constants by the already checked Schwarz estimate. -/
structure DampedCoefficients where
  rate : Fin 8 → ℝ
  rate_mem : ∀ i, rate i ∈ Icc 1 2
  bias : Fin 8 → ℝ
  bias_bound : ∀ i, |bias i| ≤ rate i - 1/8
  f : Fin 8 → State 8 → ℝ
  g : Fin 8 → State 8 → ℝ
  f_holo : ∀ i, HasNormalizedExtension (f i)
  g_holo : ∀ i, HasNormalizedExtension (g i)
  f_rest : ∀ i, f i 0 = 0

namespace DampedCoefficients

def law (C : DampedCoefficients) : UnitLaw 8 1 where
  drift x i := -(C.rate i) * x i + C.f i (Upper.project x).val / 8192
  actuator _ x i := C.bias i + C.g i (Upper.project x).val / 8192
  readout x := x 7

/-- The clipping disappears everywhere the model tests the complex extension. -/
private theorem project_eq_val {x : State 8} (hx : x ∈ cube 8) :
    (Upper.project x).val = x := congrArg Subtype.val (Upper.project_fix ⟨x,hx⟩)

private theorem coord_bound {z : Fin 8 → ℂ} (hz : z ∈ tube 8) (i : Fin 8) : ‖z i‖ ≤ 2 := by
  obtain ⟨p,hp,h⟩ := hz
  have he := norm_add_le (z i - (p i : ℂ)) (p i : ℂ)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at he
  linarith [hp i,h i]

private theorem holo_component {a b : ℝ} (ha : |a| ≤ 2) (hb : |b| ≤ 2)
    (i : Fin 8) {f : State 8 → ℝ} (hf : HasNormalizedExtension f) :
    HasNormalizedExtension (fun x => a*x i + b + f (Upper.project x).val / 8192) := by
  obtain ⟨F,hF,hbF,heq⟩ := hf
  refine ⟨fun z => (a : ℂ)*z i + (b : ℂ) + F z/8192, ?_, ?_, ?_⟩
  · exact ((differentiableOn_const _ |>.mul (differentiable_apply i).differentiableOn).add
      (differentiableOn_const _)).add (by simpa only [div_eq_mul_inv] using hF.mul (differentiableOn_const (8192 : ℂ)⁻¹))
  · intro z hz
    calc
      _ ≤ ‖(a : ℂ)*z i + (b : ℂ)‖ + ‖F z/8192‖ := norm_add_le .. 
      _ ≤ (‖(a : ℂ)*z i‖ + ‖(b : ℂ)‖) + ‖F z/8192‖ := by gcongr; exact norm_add_le .. 
      _ ≤ 2*2+2+20/8192 := by
        simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
        gcongr
        · exact coord_bound hz i
        · exact hbF z hz
      _ ≤ 20 := by norm_num
  · intro x hx
    simp [project_eq_val hx, heq x hx]

theorem holomorphic (C : DampedCoefficients) :
    (∀ i, HasNormalizedExtension (fun x => C.law.drift x i)) ∧
    (∀ j i, HasNormalizedExtension (fun x => C.law.actuator j x i)) ∧
    HasNormalizedExtension C.law.readout := by
  refine ⟨fun i => ?_,fun j i => ?_,?_⟩
  · have h : |-C.rate i| ≤ 2 := by rw [abs_neg,abs_of_nonneg (by linarith [(C.rate_mem i).1])]; exact (C.rate_mem i).2
    simpa [law] using holo_component h (b:=0) (by norm_num) i (C.f_holo i)
  · have h : |C.bias i| ≤ 2 := by linarith [C.bias_bound i,(C.rate_mem i).2]
    simpa [law] using holo_component (a:=0) (by norm_num) h i (C.g_holo i)
  · exact ⟨fun z => z 7,(differentiable_apply 7).differentiableOn,
      fun z hz => (coord_bound hz 7).trans (by norm_num),fun _ _ => rfl⟩

def residual (C : DampedCoefficients) (x : State 8) (u : Control 1) (i : Fin 8) : ℝ :=
  C.f i (Upper.project x).val/8192 + u.val 0 * (C.g i (Upper.project x).val/8192)

theorem field_eq (C : DampedCoefficients) (x : State 8) (u : Control 1) (i : Fin 8) :
    C.law.field x u i = -(C.rate i)*x i + u.val 0 * C.bias i + C.residual x u i := by
  simp [UnitLaw.field,law,residual]
  ring

private theorem clip_lip {f : State 8 → ℝ} (hf : HasNormalizedExtension f) :
    LipschitzWith 160 (fun x => f (Upper.project x).val) := by
  simpa using (Upper.normalized_lipschitz hf).to_restrict.comp Upper.project_lipschitz

theorem residual_small (C : DampedCoefficients) (x : State 8) (u : Control 1) (i : Fin 8) :
    |C.residual x u i| ≤ 1/8 := by
  have hf := Upper.normalized_bound (C.f_holo i) (Upper.project x).property
  have hg := Upper.normalized_bound (C.g_holo i) (Upper.project x).property
  unfold residual
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<8192)]
  have hu := mul_le_of_le_one_left (show 0 ≤ |C.g i (Upper.project x).val| / 8192 by positivity) (u.property 0)
  linarith

theorem residual_lip (C : DampedCoefficients) (x y : State 8) (u : Control 1) (i : Fin 8) :
    |C.residual x u i - C.residual y u i| ≤ ‖x-y‖/16 := by
  have hf := (clip_lip (C.f_holo i)).dist_le_mul x y
  have hg := (clip_lip (C.g_holo i)).dist_le_mul x y
  simp only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_ofNat] at hf hg
  unfold residual
  rw [add_sub_add_comm, ← mul_sub, ← sub_div, ← sub_div]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<8192)]
  have hu := mul_le_of_le_one_left (show 0 ≤ |C.g i (Upper.project x).val - C.g i (Upper.project y).val| / 8192 by positivity) (u.property 0)
  linarith [norm_nonneg (x-y)]

theorem continuous_field (C : DampedCoefficients) :
    Continuous (fun p : State 8 × Control 1 => C.law.field p.1 p.2) := by
  apply continuous_pi
  intro i
  simp only [field_eq,residual]
  have hu : Continuous (fun p : State 8 × Control 1 => p.2.val 0) :=
    (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)
  have hf := (clip_lip (C.f_holo i)).continuous.comp (continuous_fst (X:=State 8) (Y:=Control 1))
  have hg := (clip_lip (C.g_holo i)).continuous.comp (continuous_fst (X:=State 8) (Y:=Control 1))
  exact ((continuous_const.mul ((continuous_apply i).comp continuous_fst)).add (hu.mul continuous_const)).add
    ((hf.div_const _).add (hu.mul (hg.div_const _)))

theorem lipschitz_field (C : DampedCoefficients) (u : Control 1) :
    LipschitzWith 3 (fun x => C.law.field x u) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Real.dist_eq,field_eq,field_eq,add_sub_add_comm,add_sub_add_right_eq_sub,← mul_sub]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_neg,abs_of_nonneg (by linarith [(C.rate_mem i).1])]
  have hl := mul_le_mul (C.rate_mem i).2 (norm_le_pi_norm (x-y) i) (abs_nonneg _) (by norm_num : 0 ≤ (2:ℝ))
  simp only [Pi.sub_apply,Real.norm_eq_abs] at hl
  change _ ≤ 3 * ‖x-y‖
  linarith [C.residual_lip x y u i, norm_nonneg (x-y)]

theorem invariant (C : DampedCoefficients) (u : Input 1) (x : ℝ → State 8)
    (T : ℝ≥0) (hx₀ : x 0 ∈ cube 8) (hx : SolvesThrough C.law.field u x T) :
    x T ∈ cube 8 := by
  apply LowerFamily.invariant_of_damped _ C.rate _ u x T hx₀ hx
  intro z _ v i
  rw [field_eq,show -C.rate i*z i + v.val 0*C.bias i+C.residual z v i+C.rate i*z i =
    v.val 0 * C.bias i + C.residual z v i by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  have h := mul_le_of_le_one_left (abs_nonneg (C.bias i)) (v.property 0)
  linarith [C.bias_bound i,C.residual_small z v i]

private theorem norm_sq_le_energy {n : ℕ} (x y : State n) : ‖x-y‖^2 ≤ ∑ i, (x i-y i)^2 := by
  have hE : 0 ≤ ∑ i, (x i-y i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hN : ‖x-y‖ ≤ Real.sqrt (∑ i, (x i-y i)^2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr; intro i
    rw [Real.norm_eq_abs]; apply (Real.le_sqrt (abs_nonneg _) hE).mpr
    rw [sq_abs]; exact Finset.single_le_sum (fun j _ => sq_nonneg (x j-y j)) (Finset.mem_univ i)
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hN |>.trans (Real.sq_sqrt hE).le


/-- Eight coordinate perturbations of Lipschitz constant at most 1/16
cost at most one half of the squared Euclidean separation in the energy
estimate. The diagonal contributes at most its negative. -/
theorem dissipative (C : DampedCoefficients) (x y : State 8) (u : Control 1) :
    (∑ j, (x j-y j) * (C.law.field x u j - C.law.field y u j)) ≤
      -(1/2) * ∑ j, (x j-y j)^2 := by
  let q := ∑ j, (x j-y j)^2
  have hq : ‖x-y‖^2 ≤ q := norm_sq_le_energy _ _
  have hcross (i : Fin 8) :
      (x i-y i) * (C.residual x u i-C.residual y u i) ≤ q / 16 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    have hm := mul_le_mul (norm_le_pi_norm (x-y) i) (C.residual_lip x y u i)
      (abs_nonneg _) (norm_nonneg (x-y))
    simp only [Pi.sub_apply,Real.norm_eq_abs] at hm
    nlinarith
  have hcoords (i : Fin 8) :
      (x i-y i) * (C.law.field x u i - C.law.field y u i) ≤
        -(x i-y i)^2 + q/16 := by
    have hrate := mul_nonneg (sub_nonneg.mpr (C.rate_mem i).1) (sq_nonneg (x i-y i))
    rw [field_eq,field_eq]
    nlinarith [hcross i]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hcoords i)
  rw [Finset.sum_add_distrib,Finset.sum_neg_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  change _ ≤ -(1/2)*q
  change _ ≤ -q + 8 * (q/16) at hsum
  linarith

private theorem ac_sum {n : ℕ} (X : Fin n → ℝ → ℝ) {a b : ℝ}
    (h : ∀ i, AbsolutelyContinuousOnInterval (X i) a b) (S : Finset (Fin n)) :
    AbsolutelyContinuousOnInterval (fun s => ∑ i ∈ S, X i s) a b := by
  induction S using Finset.induction_on with
  | empty => simpa using (LipschitzWith.const (0:ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval (a:=a) (b:=b)
  | @insert i S hi ih => simpa [Finset.sum_insert hi] using (h i).fun_add ih


/-- Exponential contraction for arbitrary integral-equation solutions, using
the energy argument from Theorem A with the eight-coordinate bound above. -/
theorem contracts (C : DampedCoefficients) (u : Input 1) (x y : ℝ → State 8)
    (s t : ℝ≥0) (hst : s ≤ t)
    (hx : SolvesThrough C.law.field u x t) (hy : SolvesThrough C.law.field u y t) :
    euclideanDist (x t) (y t) ≤ exp (-((t:ℝ)-s)/2)*euclideanDist (x s) (y s) := by
  choose X aX eX dX using fun i => Bilinear.coordinate_primitive hx i
  choose Y aY eY dY using fun i => Bilinear.coordinate_primitive hy i
  let d := fun (i : Fin 8) (b : ℝ) => X i b - Y i b
  let E := fun b => exp b * ∑ i, (d i b)^2
  have hsub : uIcc (s:ℝ) t ⊆ uIcc 0 t := by
    rw [uIcc_of_le (show (s:ℝ) ≤ t from hst), uIcc_of_le (show (0:ℝ) ≤ t from t.2)]
    exact Icc_subset_Icc_left s.2
  have aD (i : Fin 8) : AbsolutelyContinuousOnInterval (d i) s t := ((aX i).sub (aY i)).mono hsub
  have aE : AbsolutelyContinuousOnInterval E s t := by
    obtain ⟨K,hK⟩ := (Real.contDiff_exp (n:=1)).contDiffOn.exists_lipschitzOnWith (by norm_num)
      (convex_Icc (min (s:ℝ) t) (max (s:ℝ) t)) isCompact_Icc
    exact hK.absolutelyContinuousOnInterval.fun_mul (ac_sum (fun i b => (d i b)^2)
      (fun i => by simpa only [sq] using (aD i).fun_mul (aD i)) _)
  have hd : ∀ᵐ b : ℝ, b ∈ uIoc (s:ℝ) t → deriv E b ≤ 0 := by
    filter_upwards [ae_all_iff.mpr dX,ae_all_iff.mpr dY] with b hX hY hb
    have hb' : b ∈ Icc (0:ℝ) t := by
      rw [uIoc_of_le (show (s:ℝ) ≤ t from hst)] at hb; exact ⟨s.2.trans hb.1.le,hb.2⟩
    let ds := fun i => C.law.field (x b) ((inputRep u).val b) i - C.law.field (y b) ((inputRep u).val b) i
    have hder (i : Fin 8) : HasDerivAt (fun v => (d i v)^2) (2*(d i b*ds i)) b := by
      convert (((hX i hb').sub (hY i hb')).pow 2) using 1; simp [d,ds]; ring
    have he := (Real.hasDerivAt_exp b).mul (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hder i))
    change deriv (exp * (fun a => ∑ i, (d i a)^2)) b ≤ 0
    rw [he.deriv,← Finset.mul_sum,← mul_add]
    apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    have hh := C.dissipative (x b) (y b) ((inputRep u).val b)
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

/-- An actual normalized eight-state, single-input member with from-rest
readout on its fourth insertion register (coordinate 7). -/
def unit (C : DampedCoefficients) : NormalizedUnit 8 1 where
  toUnitLaw := C.law
  drift_holo := C.holomorphic.1
  actuator_holo := C.holomorphic.2.1
  readout_holo := C.holomorphic.2.2
  readout_rest := rfl
  drift_rest := by
    funext i
    simp [law,project_eq_val (zero_mem_cube 8),C.f_rest]
  trajectory z _ u := (MeasurableODE.exists_solves C.law.field C.continuous_field 3 C.lipschitz_field z u).choose
  initial z _ u := (MeasurableODE.exists_solves C.law.field C.continuous_field 3 C.lipschitz_field z u).choose_spec.1
  solves z _ u := (MeasurableODE.exists_solves C.law.field C.continuous_field 3 C.lipschitz_field z u).choose_spec.2
  invariant := C.invariant
  contracts u x y s t hst _ _ hx hy := C.contracts u x y s t hst hx hy

end DampedCoefficients
end PredictiveMemory.BPhysical
