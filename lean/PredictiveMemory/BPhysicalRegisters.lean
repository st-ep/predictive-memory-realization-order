import PredictiveMemory.BPhysicalCascade

/-! Variation of constants for a physical coordinate with a modulated pole.
The forcing may use the current measurable input. -/

noncomputable section
open Real Set MeasureTheory
open scoped NNReal
namespace PredictiveMemory.BPhysical

/-- A modulated coordinate of an arbitrary physical solution satisfies the
ordered integral formula. Only its pole must be continuous along the real
trajectory. Its forcing is allowed to be discontinuous. -/
theorem register_integral {n m : ℕ} {F : State n → Control m → State n}
    {u : Input m} {x : ℝ → State n} {T : ℝ≥0} (hx : SolvesThrough F u x T)
    (i : Fin n) (a g : ℝ → ℝ) (ha : ContinuousOn a (Icc (0 : ℝ) T))
    (he : ∀ s ∈ Icc (0 : ℝ) T, F (x s) ((inputRep u).val s) i = a s * x s i + g s) :
    x T i = exp (∫ s in (0:ℝ)..T, a s) * x 0 i +
      ∫ q in (0:ℝ)..T, exp (∫ s in q..T, a s) * g q := by
  let b := fun s : ℝ => a (max 0 (min s (T : ℝ)))
  have hb : Continuous b := ha.comp_continuous (by fun_prop) (fun _ =>
    ⟨le_max_left ..,max_le T.coe_nonneg (min_le_right ..)⟩)
  have hba (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) : b s = a s := by
    simp [b,min_eq_left hs.2,max_eq_right hs.1]
  let A := fun t : ℝ => ∫ q in 0..t, b q
  have hA (s : ℝ) : HasDerivAt A (b s) s :=
    intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable 0 s)
      hb.aestronglyMeasurable.stronglyMeasurableAtFilter hb.continuousAt
  have hC : ContDiff ℝ 1 A := contDiff_one_iff_deriv.mpr
    ⟨fun s => (hA s).differentiableAt, by rwa [show deriv A = b from funext (fun s => (hA s).deriv)]⟩
  obtain ⟨K,hK⟩ := hC.neg.exp.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_Icc (min (0:ℝ) T) (max (0:ℝ) T)) isCompact_Icc
  obtain ⟨X,hX,hval,hder⟩ := Bilinear.coordinate_primitive hx i
  let H := fun s : ℝ => exp (-A s) * X s
  have hH : AbsolutelyContinuousOnInterval H 0 T := hK.absolutelyContinuousOnInterval.fun_mul hX
  have hI : (∫ s in (0:ℝ)..T, exp (-A s)*g s) = H T-H 0 := by
    rw [← hH.integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hder] with s hd hs
    have hs' : s ∈ Icc (0 : ℝ) T := by
      rw [uIoc_of_le T.coe_nonneg] at hs
      exact ⟨hs.1.le,hs.2⟩
    have hdH := ((hA s).neg.exp.mul (hd hs')).deriv
    change deriv H s = exp (-A s) * (-b s) * X s + exp (-A s) * _ at hdH
    change _ = deriv H s
    rw [hdH,he s hs',hba s hs',hval s hs']
    ring
  have H0 : H 0 = x 0 i := by simp [H,A,hval 0 ⟨le_rfl,T.coe_nonneg⟩]
  have XT : X T = x T i := hval _ ⟨T.coe_nonneg,le_rfl⟩
  rw [H0] at hI
  change _ = exp (-A T) * X T - _ at hI
  rw [XT] at hI
  have hsplit (q : ℝ) (hq : q ∈ Icc (0 : ℝ) T) :
      A T - A q = ∫ s in q..T, a s := by
    have hi := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hb.intervalIntegrable 0 q) (hb.intervalIntegrable q T)
    change (∫ s in (0:ℝ)..T, b s) - _ = _
    rw [← hi]
    change (∫ s in (0:ℝ)..q, b s) + _ - (∫ s in (0:ℝ)..q, b s) = _
    rw [add_sub_cancel_left]
    exact intervalIntegral.integral_congr fun s hs => hba s (by
      rw [uIcc_of_le hq.2] at hs; exact ⟨hq.1.trans hs.1,hs.2⟩)
  have hAT : A T = ∫ s in (0:ℝ)..T, a s := by simpa [A] using hsplit 0 ⟨le_rfl,T.coe_nonneg⟩
  rw [← hAT]
  have hfinal : (∫ q in (0:ℝ)..T, exp (∫ s in q..T, a s)*g q) =
      exp (A T) * ∫ q in (0:ℝ)..T, exp (-A q)*g q := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le T.coe_nonneg] at hq
    dsimp only
    rw [← hsplit q hq, sub_eq_add_neg,Real.exp_add,mul_assoc]
  rw [hfinal,hI]
  have hexp : exp (A T) * exp (-A T) = 1 := by rw [← exp_add]; simp
  linear_combination -(x T i) * hexp


/-- A pole and an insertion, with a prior value from the preceding register. -/
def orderedIntegral (a f z : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ q in 0..t, exp (∫ s in q..t, a s) * (f q * z q)

def fourOrdered (a f : Fin 4 → ℝ → ℝ) : ℝ → ℝ :=
  orderedIntegral (a 3) (f 3)
    (orderedIntegral (a 2) (f 2)
      (orderedIntegral (a 1) (f 1) (orderedIntegral (a 0) (f 0) (fun _ => 1))))

private theorem ordered_congr {z z' : ℝ → ℝ} (a f : ℝ → ℝ)
    (hz : ∀ s, 0 ≤ s → z s = z' s) (t : ℝ) (ht : 0 ≤ t) :
    orderedIntegral a f z t = orderedIntegral a f z' t := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  dsimp only
  rw [hz s hs.1]

private theorem ordered_scale (a f z : ℝ → ℝ) (c d : ℝ) :
    orderedIntegral a (fun s => c*f s) (fun s => d*z s) =
      fun t => (c*d)*orderedIntegral a f z t := by
  funext t
  unfold orderedIntegral
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  ring

/-- The four insertions in the four physical registers charge the same
coupling exactly four times. -/
theorem fourOrdered_scale (a f : Fin 4 → ℝ → ℝ) (σ : ℝ) (t : ℝ) :
    fourOrdered a (fun i s => σ*f i s) t = σ^4 * fourOrdered a f t := by
  have h0 := ordered_scale (a 0) (f 0) (fun _ => 1) σ 1
  simp only [mul_one] at h0
  dsimp only [fourOrdered]
  rw [h0, ordered_scale, ordered_scale, ordered_scale]
  ring

namespace Cascade

def trajectory (C : Cascade) (u : Input 1) : ℝ → State 8 :=
  C.unit.trajectory 0 (zero_mem_cube _) u

private def along {n : ℕ} (hn : n ≤ 8) (f : TubeFunction n 1) (X : ℝ → State 8) : ℝ → ℝ :=
  fun s => (f.first hn).val (X s)

/-- The poles depend only on the physical addresses and return filters. -/
def poles (C : Cascade) (X : ℝ → State 8) : Fin 4 → ℝ → ℝ :=
  ![fun s => -C.rate 2 + along (by decide) C.modW X s/8192,
    fun _ => -C.rate 3,
    fun s => -C.rate 4 + along (by decide) C.modR X s/8192,
    fun _ => -C.rate 5]

/-- The two closing insertions use the current measured input. -/
def insertions (C : Cascade) (X : ℝ → State 8) (u : Input 1) : Fin 4 → ℝ → ℝ :=
  ![fun s => along (by decide) C.enter X s/8192,
    fun s => (along (by decide) C.closeW X s + ((inputRep u).val s).val 0*along (by decide) C.closeWInput X s)/8192,
    fun s => along (by decide) C.openR X s/8192,
    fun s => (along (by decide) C.closeR X s + ((inputRep u).val s).val 0*along (by decide) C.closeRInput X s)/8192]

private def prior (X : ℝ → State 8) : Fin 4 → ℝ → ℝ :=
  ![fun _ => 1,fun s => X s 4,fun s => X s 5,fun s => X s 6]

private abbrev slot : Fin 4 → Fin 8 := ![4,5,6,7]

private theorem stage (C : Cascade) (u : Input 1) (i : Fin 4) (t : ℝ≥0) :
    C.trajectory u t (slot i) = orderedIntegral (C.poles (C.trajectory u) i)
      (C.insertions (C.trajectory u) u i) (prior (C.trajectory u) i) t := by
  let X := C.trajectory u
  have hx (T : ℝ≥0) : SolvesThrough C.unit.field u X T := C.unit.solves _ _ _ T
  have ini : X 0 = 0 := C.unit.initial _ _ _
  have hm (s : ℝ) (hs : 0 ≤ s) : X s ∈ cube 8 :=
    C.unit.invariant u X ⟨s,hs⟩ (ini ▸ zero_mem_cube 8) (hx _)
  have hc (f : TubeFunction 4 1) : ContinuousOn (along (by decide) f X) (Icc (0:ℝ) t) :=
    (Upper.normalized_lipschitz ((f.first (n:=8) (by decide)).widen (b:=20) (by norm_num)).normalized).continuousOn.comp
      (Replay.solves_continuousOn (hx t)) (fun s hs => hm s hs.1)
  have hp : ContinuousOn (C.poles X i) (Icc (0:ℝ) t) := by
    fin_cases i <;> simp only [poles] <;> first
        | exact continuousOn_const
        | exact continuousOn_const.add ((hc C.modW).div_const _)
        | exact continuousOn_const.add ((hc C.modR).div_const _)
  have he (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) :
      C.unit.field (X s) ((inputRep u).val s) (slot i) =
      C.poles X i s * X s (slot i) + C.insertions X u i s * prior X i s := by
    rw [C.unit_field (hm s hs.1)]
    fin_cases i <;> simp [field,poles,insertions,prior,slot,along,TubeFunction.first] <;> ring
  have hv := register_integral (hx t) (slot i) (C.poles X i)
    (fun s => C.insertions X u i s * prior X i s) hp he
  rw [ini] at hv
  simpa only [Pi.zero_apply,mul_zero,zero_add] using hv

/-- The output of the last physical register is the four-fold ordered
integral on every measured input and at every nonnegative observation time. -/
theorem readout_eq_fourOrdered (C : Cascade) (u : Input 1) (t : ℝ≥0) :
    C.unit.readout (C.trajectory u t) =
      fourOrdered (C.poles (C.trajectory u)) (C.insertions (C.trajectory u) u) t := by
  let X := C.trajectory u
  let a := C.poles X
  let f := C.insertions X u
  let I1 := orderedIntegral (a 0) (f 0) (fun _ => 1)
  let I2 := orderedIntegral (a 1) (f 1) I1
  let I3 := orderedIntegral (a 2) (f 2) I2
  have h1 (s : ℝ) (hs : 0 ≤ s) : X s 4 = I1 s := C.stage u 0 ⟨s,hs⟩
  have h2 (s : ℝ) (hs : 0 ≤ s) : X s 5 = I2 s :=
    (C.stage u 1 ⟨s,hs⟩).trans (ordered_congr _ _ h1 s hs)
  have h3 (s : ℝ) (hs : 0 ≤ s) : X s 6 = I3 s :=
    (C.stage u 2 ⟨s,hs⟩).trans (ordered_congr _ _ h2 s hs)
  exact (C.stage u 3 t).trans (ordered_congr _ _ h3 t t.coe_nonneg)

end Cascade
end PredictiveMemory.BPhysical
