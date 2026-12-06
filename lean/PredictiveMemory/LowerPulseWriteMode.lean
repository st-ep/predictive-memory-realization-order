import PredictiveMemory.LowerPulseInitial
import PredictiveMemory.LowerFamilyObservables
import PredictiveMemory.LowerWriteCharts

/-! On a real-time pulse, a transported inverse-Jacobian row paired with a
true first variation accumulates precisely the reserved-input forcing term. -/
noncomputable section
open Set Metric Filter Matrix MvPolynomial MeasureTheory Finset
open scoped Topology NNReal
namespace PredictiveMemory.LowerFamily.PulseLift
open LowerPulse

def rowPair {n : ℕ} (b : State (n+1)) (z : Coord ℂ (extra n)) (v : Coord ℂ n) : ℂ :=
  ∑ j, ((b j:ℂ) + z (ySlot j)) * v j

theorem write_projection {n : ℕ} (Q : Field n) (b : State (n+1)) {R δ M : ℝ}
    (base : PulseChart Q R δ M) (rows : PulseChart (writeField b Q) R δ M)
    (z : Coord ℂ (extra n)) {d : ℂ} (hd : ‖d‖<δ) (hz : ‖z‖<R/2) :
    base.path (d,z ∘ xSlot) = fun i => rows.path (d,z) (xSlot i) := by
  apply polynomial_integral_unique Q d (z ∘ xSlot)
  intro f hf i t; rcases hf with rfl|hf
  · exact base.integral _ _ hd ((base_norm z).trans_lt hz) i t
  · rw [mem_singleton_iff.mp hf]
    have h := rows.integral _ _ hd hz (xSlot i) t
    simpa only [fieldValue,writeField,xSlot,Fin.addCases_left,outer,aeval_rename,Function.comp_apply,pathAt,pathValue] using h

private theorem pairing_identity {ι : Type*} [Fintype ι] (d c : ℂ)
    (u v g : ι → ℂ) (J : ι → ι → ℂ) :
    (∑ i : ι, ((d*(-∑ j : ι,u j*J j i))*v i + u i*(d*((∑ j : ι,J i j*v j)+c*g i)))) =
      d*c*∑ i : ι,u i*g i := by
  have swap : (∑ i : ι, (∑ j : ι,u j*J j i)*v i) = ∑ i : ι, u i*(∑ j : ι,J i j*v j) := by
    simp only [sum_mul,mul_sum,mul_assoc]; rw [sum_comm]
  calc
    _ = -d*(∑ i : ι,(∑ j : ι,u j*J j i)*v i) + d*(∑ i : ι,u i*(∑ j : ι,J i j*v j)) + d*c*(∑ i : ι,u i*g i) := by
      have expand (a b : ι → ℂ) :
          (∑ i : ι, ((d*(-a i))*v i + u i*(d*(b i+c*g i)))) =
            -d*(∑ i : ι,a i*v i) + d*(∑ i : ι,u i*b i) + d*c*(∑ i : ι,u i*g i) := by
        simp only [mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro i _; ring
      exact expand _ _
    _ = _ := by rw [swap]; ring

theorem row_derivative {n : ℕ} (Q A : Field n) (b : State (n+1))
    (z : ℝ → Coord ℂ (extra n)) (v : ℝ → Coord ℂ n) (d c : ℂ) {t : ℝ} {s : Set ℝ}
    (hz : HasDerivWithinAt z (d • fieldValue (writeField b Q) (z t)) s t)
    (hv : HasDerivWithinAt v (d • (fderiv ℂ (fieldValue Q) (z t ∘ xSlot) (v t) + c • fieldValue A (z t ∘ xSlot))) s t) :
    HasDerivWithinAt (fun τ => rowPair b (z τ) (v τ)) (d*c*aeval (z t) (writeObs b A)) s t := by
  let u := fun j => (b j:ℂ)+z t (ySlot j)
  let J := fun i j => aeval (z t ∘ xSlot) (pderiv j (Q i))
  let g := fieldValue A (z t ∘ xSlot)
  have hr (i : Fin (n+1)) : fieldValue (writeField b Q) (z t) (ySlot i) = -(∑ j,u j*J j i) := by
    simp only [fieldValue,writeField,ySlot,Fin.addCases_right,map_neg,map_sum,row,map_add,aeval_X,map_mul,aeval_C,outer,aeval_rename]; rfl
  have hj (i : Fin (n+1)) : (fderiv ℂ (fieldValue Q) (z t ∘ xSlot) (v t)) i = ∑ j,J i j*v t j := by
    change (fderiv ℂ (evalField Q) _ _ ) i = _
    rw [(hasFDeriv_field Q _).fderiv]
    simp [J,differential,ContinuousLinearMap.sum_apply]
  have hobs : aeval (z t) (writeObs b A) = ∑ j,u j*g j := by
    simp only [writeObs,row,map_sum,map_mul,map_add,aeval_C,aeval_X,outer,aeval_rename]; rfl
  rw [hobs,← pairing_identity d c u (v t) g J]
  apply HasDerivWithinAt.fun_sum; intro i _
  have hrow := (hasDerivWithinAt_pi.mp hz (ySlot i)).const_add (b i:ℂ)
  have hvar := hasDerivWithinAt_pi.mp hv i
  convert hrow.mul hvar using 1
  change _ = (d*fieldValue (writeField b Q) (z t) (ySlot i))*v t i + u i*(d*((fderiv ℂ (fieldValue Q) _ _ ) i + c*g i))
  rw [hr,hj]

theorem row_transport {n k : ℕ} (hk : 0<k) (ξ : Units n k) (b : State (n+1)) (hb : ‖b‖≤1)
    (e : Option Bool) (z : Coord ℂ (extra n)) (V : ℝ → Coord ℂ n) (d c : ℂ)
    (hd : ‖d‖<timeRadius n) (hz : ‖z‖<(1/2:ℝ)/2) (hc : ContinuousOn V (Icc 0 1))
    (hV : ∀ t∈Ico (0:ℝ) 1, let Y := pathAt ((baselineChart hk ξ b hb e).path (d,z)) t
      HasDerivWithinAt V (d • (fderiv ℂ (fieldValue (eventField ξ e)) (Y ∘ xSlot) (V t) +
        c • fieldValue (B ξ) (Y ∘ xSlot))) (Ici t) t) :
    rowPair b ((baselineChart hk ξ b hb e).flow (d,z)) (V 1) - rowPair b z (V 0) =
      d*c * ∫ t in (0:ℝ)..1, rowObservable ξ b (pathAt ((baselineChart hk ξ b hb e).path (d,z)) t) := by
  let C := baselineChart hk ξ b hb e
  let Y := pathAt (C.path (d,z))
  let u := fun t => rowPair b (Y t) (V t)
  let g := fun t => rowObservable ξ b (Y t)
  have hY : Continuous Y := continuous_pathAt _
  have hu : ContinuousOn u (Icc 0 1) := by
    apply continuousOn_finset_sum; intro i _
    exact (continuousOn_const.add ((continuous_apply _).comp hY).continuousOn).mul ((continuous_apply _).comp_continuousOn hc)
  have hdiff : Differentiable ℂ (rowObservable ξ b) := fun z' => (hasFDeriv_poly (writeObs b (B ξ)) z').differentiableAt
  have hg : Continuous g := hdiff.continuous.comp hY
  have ht := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f:=u) (f':=fun t => d*c*g t) zero_le_one hu (fun t ht =>
    (row_derivative _ _ b Y V d c (C.path_time_derivative hd hz ⟨ht.1.le,ht.2⟩) (hV t ⟨ht.1.le,ht.2⟩)).mono Ioi_subset_Ici_self)
    ((continuous_const.mul hg).intervalIntegrable (a:=0) (b:=1))
  rw [intervalIntegral.integral_const_mul] at ht
  have h₀ : Y 0=z := C.path_start hd hz
  have h₁ : Y 1=C.flow (d,z) := by ext i; simp [Y,pathAt,pathValue,PulseChart.flow,terminal,timeClip]
  simpa only [u,g,h₀,h₁] using ht.symm

end PredictiveMemory.LowerFamily.PulseLift
