import PredictiveMemory.LowerPulseWriterTangent
import PredictiveMemory.LowerPulseWriteMode
import PredictiveMemory.LowerWriteEdges

/-! The base projection of every row chart agrees throughout each actual cell
with the writer's zero-amplitude trajectory, including both switching times. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology NNReal
namespace PredictiveMemory.LowerFamily.PulseLift
open LowerPulse

private theorem zero_slot {n q : ℕ} (τ : Fin q → ℝ≥0) (U : SchedulePath n q)
    (i : Fin q) (hi : i.val=0) : pathValue (scheduleIntegral n τ U i) zeroTime = 0 := by
  cases q with
  | zero => exact i.elim0
  | succ q =>
    have h : i=0 := Fin.ext hi
    rw [h]; exact scheduleIntegral_start _ _

private theorem adjacent_slots {n q : ℕ} (τ : Fin q → ℝ≥0) (U : SchedulePath n q)
    (i j : Fin q) (hi : i.val+1=j.val) :
    pathValue (scheduleIntegral n τ U i) oneTime = pathValue (scheduleIntegral n τ U j) zeroTime := by
  cases q with
  | zero => exact i.elim0
  | succ q =>
    let p : Fin q := ⟨i.val,by have := j.isLt; omega⟩
    have h₀ : i=p.castSucc := Fin.ext rfl
    have h₁ : j=p.succ := Fin.ext hi.symm
    rw [h₀,h₁]; exact scheduleIntegral_switch _ _ p

theorem base_projection_of_pathOfCell {n k j : ℕ} (hk : 0<k) (ξ : Units n k) (b : Fin (n+1))
    (cs : List (WriteCell j)) (W : LocalWriter ξ cs) {T : ℝ}
    (ht : (((cs.map WriteCell.duration).sum:ℝ≥0):ℝ)≤T)
    (hd : T<timeRadius n) (hb : T*size n<1/4) (l : Fin cs.length) :
    W.path 0 l = fun i => pathOfCell hk ξ b cs l (xSlot i) := by
  let Y := W.path 0
  let U := scheduleVelocity (fun _ : Fin cs.length => A n) (fun _ => B ξ) (cellParams cs 0,Y)
  let τ := cellDuration cs
  have eq : Y = scheduleIntegral _ τ U := by
    have h := W.integral 0 (by norm_num)
    have h₀ : (fun _ : Fin cs.length => constantPath (n+1) 0) = 0 := funext (fun _ => map_zero _)
    simpa only [h₀,zero_add] using h
  have hv (p : Fin cs.length) (t : PulseTime) :
      pathValue (U p) t = fieldValue (eventField ξ (cellLabel (cs.get p))) (pathValue (Y p) t) := by
    rw [←cell_baseline_field ξ cs p]; exact velocity_value .. 
  let rowPath := fun p => pathOfCell hk ξ b cs p
  let incoming := fun p : Fin cs.length => prefixRow hk ξ b cs p.val
  have cell (p : Fin cs.length) (hstart : pathValue (Y p) zeroTime = incoming p ∘ xSlot) :
      Y p = fun i => rowPath p (xSlot i) := by
    let Q := eventField ξ (cellLabel (cs.get p))
    let d : ℂ := ((τ p:ℝ):ℂ)
    apply polynomial_integral_unique Q d (incoming p ∘ xSlot)
    intro v h a t; rcases h with rfl|h
    · have e' (s : PulseTime) : Y p a s = scheduleIntegral _ τ U p a s :=
        congrArg (fun y : SchedulePath (n+1) cs.length => y p a s) eq
      rw [e' t,scheduleIntegral_on_slot τ U p a t,← e' zeroTime,← hstart]; congr 2
      apply intervalIntegral.integral_congr; intro s _; exact congrFun (hv p (timeClip s)) a
    · rw [mem_singleton_iff.mp h]
      obtain ⟨h₁,h₂,_⟩ := pathOfCell_small hk ξ b cs p ht hd hb
      have H := (baselineChart hk ξ (basisRow b) (basisRow_bound b) (cellLabel (cs.get p))).integral d (incoming p)
        ((Complex.norm_of_nonneg (cs.get p).duration.coe_nonneg).trans_lt h₁) h₂ (xSlot a) t
      simpa only [fieldValue,writeField,xSlot,Fin.addCases_left,outer,MvPolynomial.aeval_rename,Function.comp_apply,pathAt,pathValue] using H
  suffices E : ∀ a : ℕ, ∀ p : Fin cs.length, p.val=a → Y p = fun i => rowPath p (xSlot i) from E _ l rfl
  intro a; induction a using Nat.strong_induction_on with
  | h a ih =>
    intro p hp; apply cell p; by_cases h : p.val=0
    · calc
        _ = (0:Coord ℂ n) := by rw [eq]; exact zero_slot τ U p h
        _ = _ := by funext i; simp [incoming,h]
    · let prev : Fin cs.length := ⟨p.val-1,by have := p.isLt; omega⟩
      have hprev : prev.val+1=p.val := by dsimp [prev]; omega
      have hstep : pathValue (Y prev) oneTime = pathValue (Y p) zeroTime := by
        rw [eq]; exact adjacent_slots τ U prev p hprev
      rw [←hstep,ih prev.val (by dsimp [prev]; omega) prev rfl]
      have H := pathOfCell_stop hk ξ b cs prev
      rw [hprev] at H
      change _ = prefixRow hk ξ b cs p.val ∘ xSlot
      rw [←H]; funext i; simp [rowPath,pathAt,pathValue,timeClip,oneTime]

end PredictiveMemory.LowerFamily.PulseLift
