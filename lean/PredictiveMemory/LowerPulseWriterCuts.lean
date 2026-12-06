import PredictiveMemory.LowerPulseWriterTangent
import PredictiveMemory.LowerPulseWriteMode
import PredictiveMemory.LowerWriteEdges

/-! Time-ordered tangent values at every cut and telescoping of
the transported local writing row. -/

noncomputable section
open Set Metric Filter Matrix MeasureTheory
open scoped NNReal Topology
namespace PredictiveMemory.LowerPulse

def scheduleCut {n q : ℕ} (Y : SchedulePath n q) : ℕ → Fin n → ℂ
  | 0 => 0
  | k+1 => if hk : k<q then terminal n (Y ⟨k,hk⟩) else 0

theorem scheduleCut_end {n q : ℕ} (Y : SchedulePath n q) : scheduleCut Y q = LowerFamily.scheduleEnd n q Y := by
  cases q with
  | zero => rfl
  | succ q => simp only [scheduleCut,Nat.lt_succ_self,dif_pos]; rfl

theorem pathAt_zeroTime {n : ℕ} (Y : PathState n) : pathAt Y 0 = pathValue Y zeroTime := by
  rw [pathAt,show timeClip 0 = zeroTime from Subtype.ext (by simp [timeClip,zeroTime])]

theorem pathAt_oneTime {n : ℕ} (Y : PathState n) : pathAt Y 1 = terminal n Y := by
  rw [pathAt,show timeClip 1 = oneTime from Subtype.ext (by simp [timeClip,oneTime])]
  rfl

theorem scheduleCut_stop {n q : ℕ} (Y : SchedulePath n q) (i : Fin q) : pathAt (Y i) 1 = scheduleCut Y (i.val+1) := by
  rw [pathAt_oneTime,scheduleCut,dif_pos i.isLt]

theorem scheduleCut_start {n q : ℕ} (τ : Fin q → ℝ≥0) (Y W : SchedulePath n q)
    (e : Y = (fun _ => constantPath n 0) + scheduleIntegral n τ W) (i : Fin q) :
    pathAt (Y i) 0 = scheduleCut Y i.val := by
  have e₀ : (fun _ : Fin q => constantPath n 0) = 0 := funext (fun _ => map_zero _)
  rw [e₀,zero_add] at e
  subst Y
  cases q with
  | zero => exact i.elim0
  | succ q =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (pathAt_zeroTime _).trans (scheduleIntegral_start τ W)
    · rw [pathAt_zeroTime]
      have h := scheduleIntegral_switch τ W j
      exact h.symm.trans ((scheduleCut_stop _ j.castSucc) ▸ (by rw [pathAt_oneTime]; rfl))

end PredictiveMemory.LowerPulse

namespace PredictiveMemory.LowerFamily.PulseLift
open LowerPulse

theorem cellDirection_single {j : ℕ} (i : Fin j) (c : WriteCell j) :
    cellDirection c (embedAmplitude j (EuclideanSpace.single i 1)) = if c.source = Sum.inr i then 1 else 0 := by
  cases c with | mk d s =>
    cases s with
    | inl b => simp [cellDirection]
    | inr k =>
      by_cases h : k=i
      · subst k; simp [cellDirection,embedAmplitude,EuclideanSpace.single_apply]
      · simp [cellDirection,embedAmplitude,EuclideanSpace.single_apply,h]

/-- The real part of the physical inverse row applied to the actual endpoint
derivative. For an arbitrary parameter direction only its matching reserve
intervals contribute. The projection hypothesis identifies the base component
of the lifted row with the variation's trajectory in each pulse. -/
theorem local_column_sum_of_projection {n k j : ℕ} (hk : 0<k) (ξ : Units n k) (i : Fin (n+1))
    (cs : List (WriteCell j)) (W : LocalWriter ξ cs) (p : Fin j) {T : ℝ}
    (hT : (((cs.map WriteCell.duration).sum:ℝ≥0):ℝ) ≤ T) (hd : T<timeRadius n) (hS : T*size n<1/4)
    (proj : ∀ l : Fin cs.length, W.path 0 l = fun m => pathOfCell hk ξ i cs l (xSlot m)) :
    (rowPair (basisRow i) (prefixRow hk ξ i cs cs.length)
      (scheduleEnd _ _ (W.tangent (embedAmplitude _ (EuclideanSpace.single p 1))))).re =
      ∑ l : Fin cs.length, if (cs.get l).source = Sum.inr p then ((cs.get l).duration:ℝ) *
        ∫ t in (0:ℝ)..1, (rowObservable ξ (basisRow i) (pathAt (pathOfCell hk ξ i cs l) t)).re else 0 := by
  let a := embedAmplitude j (EuclideanSpace.single p 1)
  let v := W.tangent a
  let H := fun q => rowPair (basisRow i) (prefixRow hk ξ i cs q) (scheduleCut v q)
  have step (l : Fin cs.length) : H (l.val+1) - H l.val = ((cs.get l).duration:ℝ) * cellDirection (cs.get l) a *
      ∫ t in (0:ℝ)..1, rowObservable ξ (basisRow i) (pathAt (pathOfCell hk ξ i cs l) t) := by
    have hp := pathOfCell_small hk ξ i cs l hT hd hS
    let d := ((cs.get l).duration:ℝ)
    have hh := row_transport hk ξ (basisRow i) (basisRow_bound i) (cellLabel (cs.get l)) (prefixRow hk ξ i cs l.val)
      (pathAt (v l)) (d:ℂ) (cellDirection (cs.get l) a) ((Complex.norm_of_nonneg (cs.get l).duration.2).trans_lt hp.1) hp.2.1
      (continuous_pathAt _).continuousOn (by
        intro t ht
        have h := W.tangent_ode a l ht
        rw [proj l] at h
        exact h)
    have estart := scheduleCut_start _ _ _ (W.tangent_integral a) l
    have estop := scheduleCut_stop v l
    have ere := pathOfCell_stop hk ξ i cs l
    rw [pathAt_oneTime] at ere
    change rowPair _ (terminal _ (pathOfCell hk ξ i cs l)) (pathAt (v l) 1) - _ = _ at hh
    rw [ere,estop,estart] at hh
    exact hh
  have total : H cs.length-H 0 = ∑ l : Fin cs.length, (H (l.val+1)-H l.val) := by
    rw [Fin.sum_univ_eq_sum_range (fun l => H (l+1)-H l),Finset.sum_range_sub]
  simp_rw [step] at total
  have hzero : H 0 = 0 := by simp [H,rowPair,scheduleCut]
  rw [hzero,sub_zero] at total
  have htotal := congrArg Complex.re total
  simp only [Complex.re_sum] at htotal
  rw [← scheduleCut_end]
  apply htotal.trans
  apply Finset.sum_congr rfl; intro l _
  have hc : Continuous (fun t => rowObservable ξ (basisRow i) (pathAt (pathOfCell hk ξ i cs l) t)) :=
    (show Differentiable ℂ (rowObservable ξ (basisRow i)) from fun z => (hasFDeriv_poly _ z).differentiableAt).continuous.comp (continuous_pathAt _)
  have hi := Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (a:=0) (b:=1) (μ:=volume))
  rw [show a = _ from rfl,cellDirection_single]
  simp only [Complex.reCLM_apply] at hi
  split_ifs with he <;> simp [Complex.mul_re,hi]

end PredictiveMemory.LowerFamily.PulseLift
