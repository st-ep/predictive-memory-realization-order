import PredictiveMemory.CubicWireExpansion
import PredictiveMemory.BPhysicalProducts

noncomputable section
open Real Set MeasureTheory Finset
namespace PredictiveMemory.CubicExperiment.PhaseGate
open BPhysical

def Wires.replacedValue {m : ℕ} (W : Wires m) (θ : ℝ) (u : Input 1) (s t : ℝ) :=
  readField W.enter u s*(∏ i,expDifference θ (W.moment u s t i))*W.endValue u t

theorem Wires.end_abs {m : ℕ} (W : Wires m) (u : Input 1) (t : ℝ) : |W.endValue u t| ≤ 2 := by
  apply (abs_add_le ..).trans
  rw [abs_mul]
  have h := mul_le_one₀ (Bilinear.signal_bound u t) (abs_nonneg _) (readField_abs W.input u t)
  linarith only [readField_abs W.close u t,h]

/-- The two independent arms share a single small step θ. Their four
end insertions cost at most four after normalization. -/
theorem Wires.pair_error {m : ℕ} (w v : Wires m) (u : Input 1) {rw tw rr tr θ : ℝ}
    (hw : rw ≤ tw) (hv : rr ≤ tr) (hθ : 0 < θ) :
    let Δ := tw-rw+(tr-rr)
    let p := m+m
    |w.replacedValue θ u rw tw*v.replacedValue θ u rr tr-w.value u rw tw*v.value u rr tr| ≤
      4*(p*θ*(1+Δ)^(p+1)*exp (p*θ*Δ)) := by
  let Δ := tw-rw+(tr-rr)
  let f : Fin (m+m) → ℝ := Fin.addCases (w.moment u rw tw) (v.moment u rr tr)
  have dw := sub_nonneg.mpr hw
  have dv := sub_nonneg.mpr hv
  have bd (i : Fin (m+m)) : |f i| ≤ Δ := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [f,Fin.addCases_left]; exact (w.moment_bound u hw j).trans (le_add_of_nonneg_right dv)
    · simp only [f,Fin.addCases_right]; exact (v.moment_bound u hv j).trans (le_add_of_nonneg_left dw)
  have h := expDifference_product_error f (add_nonneg dw dv) hθ bd
  simp only [Fin.prod_univ_add,f,Fin.addCases_left,Fin.addCases_right] at h
  let e := readField w.enter u rw*w.endValue u tw * (readField v.enter u rr*v.endValue u tr)
  have ends : |e| ≤ 4 := by
    dsimp only [e]; rw [abs_mul,abs_mul,abs_mul]
    have wb := mul_le_mul (readField_abs w.enter u rw) (w.end_abs u tw) (abs_nonneg _) zero_le_one
    have vb := mul_le_mul (readField_abs v.enter u rr) (v.end_abs u tr) (abs_nonneg _) zero_le_one
    exact (mul_le_mul wb vb (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)).trans (by norm_num)
  dsimp only
  rw [show w.replacedValue θ u rw tw*v.replacedValue θ u rr tr-w.value u rw tw*v.value u rr tr=
    e*((∏ i,expDifference θ (w.moment u rw tw i))*(∏ i,expDifference θ (v.moment u rr tr i))-
        (∏ i,w.moment u rw tw i)*(∏ i,v.moment u rr tr i)) by unfold Wires.replacedValue Wires.value e; ring,abs_mul]
  exact mul_le_mul ends h (abs_nonneg _) (by norm_num)

abbrev Mask (m : ℕ) := Fin m → Bool

def maskWeight {m : ℕ} (θ : ℝ) (b : Mask m) := ∏ i, (if b i then (1:ℝ) else -1)/θ

def select (b : Bool) (z : ℝ) := if b then z else 0

theorem difference_expansion {m : ℕ} (θ : ℝ) (f : Fin m → ℝ) :
    ∏ i,expDifference θ (f i) = ∑ b : Mask m,maskWeight θ b*exp (∑ i,select (b i) (θ*f i)) := by
  let v := fun i (b : Bool) => ((if b then (1:ℝ) else -1)/θ)*exp (select b (θ*f i))
  have eq (i) : expDifference θ (f i)=∑ b,v i b := by
    simp [expDifference,v,select,div_eq_mul_inv]; ring
  simp_rw [eq]
  rw [Fintype.prod_sum]
  apply sum_congr rfl; intro b _
  simp only [v,prod_mul_distrib,exp_sum,maskWeight]

theorem weight_sum {m : ℕ} {θ : ℝ} (hp : 0 < θ) : ∑ b : Mask m, |maskWeight θ b| = (2/θ)^m := by
  have e (b : Bool) : |(if b then (1:ℝ) else -1)/θ|=1/θ := by
    cases b <;> simp [abs_div,abs_of_pos hp]
  simp only [maskWeight,abs_prod,e,prod_const,card_univ,Fintype.card_fin,sum_const,nsmul_eq_mul,Fintype.card_fun,Fintype.card_bool]
  push_cast; simp [div_eq_mul_inv,mul_pow]

end PredictiveMemory.CubicExperiment.PhaseGate
