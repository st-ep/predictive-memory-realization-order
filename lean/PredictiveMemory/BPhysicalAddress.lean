import PredictiveMemory.BPhysicalRegisters

/-! The common physical addresses and the two continuously running filters,
written directly as functions of the measured input. All four are initialized
only once, at rest. -/

noncomputable section
open Real Set MeasureTheory
open scoped NNReal
namespace PredictiveMemory.BPhysical

private theorem linear_coordinate {n : ℕ} {F : State n → Control 1 → State n}
    {u : Input 1} {X : ℝ → State n} {t : ℝ≥0} (hx : SolvesThrough F u X t)
    (i : Fin n) (l : ℝ) (g : ℝ → ℝ) (ini : X 0 i = 0)
    (h : ∀ s ∈ Icc (0:ℝ) t, F (X s) ((inputRep u).val s) i = -l*X s i+g s) :
    X t i = Bilinear.response l 0 g t := by
  obtain ⟨_,hresp⟩ := LowerFamily.response_of_solves hx i l
  rw [hresp t ⟨t.coe_nonneg,le_rfl⟩,ini]
  unfold Bilinear.response
  congr 2
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.coe_nonneg] at hs
  dsimp only
  rw [h s hs]
  ring

/-- The same address pair drives every signed summand. -/
def addresses (u : Input 1) (s : ℝ) : State 2 :=
  ![Bilinear.response 1 0 (fun q => Bilinear.signal u q / 2) s,
    Bilinear.response 2 0 (Bilinear.signal u) s]

def firstCoords {k : ℕ} (h : k ≤ 8) (x : State 8) : State k := fun i => x (i.castLE h)

namespace Cascade

private theorem in_cube (C : Cascade) (u : Input 1) (s : ℝ) (hs : 0 ≤ s) :
    C.trajectory u s ∈ cube 8 :=
  C.unit.invariant u (C.trajectory u) ⟨s,hs⟩ (by rw [trajectory,C.unit.initial]; exact zero_mem_cube _) (C.unit.solves _ _ _ _)

theorem addresses_eq (C : Cascade) (u : Input 1) {s : ℝ} (hs : 0 ≤ s) :
    firstCoords (by decide : 2 ≤ 8) (C.trajectory u s) = addresses u s := by
  let T : ℝ≥0 := ⟨s,hs⟩
  let X := C.trajectory u
  have hX : SolvesThrough C.unit.field u X T := C.unit.solves _ _ _ _
  have ini : X 0 = 0 := C.unit.initial _ _ _
  ext1 i
  fin_cases i
  · apply linear_coordinate hX 0 1 _ (by simp [ini])
    intro q hq
    rw [C.unit_field (C.in_cube u q hq.1)]
    simp [field,Bilinear.signal,X]
  · apply linear_coordinate hX 1 2 _ (by simp [ini])
    intro q hq
    rw [C.unit_field (C.in_cube u q hq.1)]
    simp [field,Bilinear.signal,X]

/-- Each return filter samples the entire common address history at its own
fixed pole. In particular it runs through the gap between the two spans. -/
def filtered (C : Cascade) (u : Input 1) (s : ℝ) (i : Fin 2) : ℝ :=
  Bilinear.response (C.rate (i.castLE (by decide))) 0
    (fun q => (C.filter i).val (addresses u q)/8192) s

theorem filters_eq (C : Cascade) (u : Input 1) {s : ℝ} (hs : 0 ≤ s) (i : Fin 2) :
    C.trajectory u s (![2,3] i : Fin 8) = C.filtered u s i := by
  let T : ℝ≥0 := ⟨s,hs⟩
  let X := C.trajectory u
  have hX : SolvesThrough C.unit.field u X T := C.unit.solves _ _ _ _
  have ini : X 0 = 0 := C.unit.initial _ _ _
  unfold filtered
  apply linear_coordinate hX _ _ _ (by simp [ini])
  intro q hq
  rw [C.unit_field (C.in_cube u q hq.1),← C.addresses_eq u hq.1]
  fin_cases i <;> rfl

/-- A source-only description of the prefix used in an ordered integral.
Coordinates beyond this prefix never enter any insertion or pole. -/
def sourcePrefix (C : Cascade) (u : Input 1) (s : ℝ) : State 8 :=
  ![addresses u s 0,addresses u s 1,C.filtered u s 0,C.filtered u s 1,0,0,0,0]

private theorem prefix_eq (C : Cascade) (u : Input 1) {s : ℝ} (hs : 0 ≤ s) :
    firstCoords (by decide : 4 ≤ 8) (C.trajectory u s) =
      firstCoords (by decide : 4 ≤ 8) (C.sourcePrefix u s) := by
  ext1 i
  fin_cases i
  · exact congrFun (C.addresses_eq u hs) 0
  · exact congrFun (C.addresses_eq u hs) 1
  · exact C.filters_eq u hs 0
  · exact C.filters_eq u hs 1

private theorem addr_source (C : Cascade) (u : Input 1) {s : ℝ} (hs : 0 ≤ s) :
    firstCoords (by decide : 2 ≤ 8) (C.trajectory u s) =
      firstCoords (by decide : 2 ≤ 8) (C.sourcePrefix u s) := by
  rw [C.addresses_eq u hs]; ext1 i; fin_cases i <;> rfl

private theorem poles_eq (C : Cascade) (u : Input 1) (i : Fin 4) (s : ℝ) (hs : 0 ≤ s) :
    C.poles (C.trajectory u) i s = C.poles (C.sourcePrefix u) i s := by
  fin_cases i
  · exact congrArg (fun b => -C.rate 2 + C.modW.val b/8192) (C.prefix_eq u hs)
  · rfl
  · exact congrArg (fun b => -C.rate 4 + C.modR.val b/8192) (C.prefix_eq u hs)
  · rfl

private theorem insertions_eq (C : Cascade) (u : Input 1) (i : Fin 4) (s : ℝ) (hs : 0 ≤ s) :
    C.insertions (C.trajectory u) u i s = C.insertions (C.sourcePrefix u) u i s := by
  fin_cases i
  · exact congrArg (fun a => C.enter.val a/8192) (C.addr_source u hs)
  · exact congrArg (fun a => (C.closeW.val a + ((inputRep u).val s).val 0*C.closeWInput.val a)/8192)
      (C.addr_source u hs)
  · exact congrArg (fun a => C.openR.val a/8192) (C.addr_source u hs)
  · exact congrArg (fun a => (C.closeR.val a + ((inputRep u).val s).val 0*C.closeRInput.val a)/8192)
      (C.addr_source u hs)

private theorem ordered_agreement {a b f g x y : ℝ → ℝ}
    (hA : ∀ s, 0 ≤ s → a s = b s) (hF : ∀ s, 0 ≤ s → f s = g s)
    (hX : ∀ s, 0 ≤ s → x s = y s) (t : ℝ) (ht : 0 ≤ t) :
    orderedIntegral a f x t = orderedIntegral b g y t := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  dsimp only
  rw [hF s hs.1,hX s hs.1]
  have eqPole : (∫ q in s..t, a q) = ∫ q in s..t, b q :=
    intervalIntegral.integral_congr fun q hq => hA q (by
      rw [uIcc_of_le hs.2] at hq; exact hs.1.trans hq.1)
  rw [eqPole]

/-- The four ordered integrals use only the specified input, the fixed
address, and the fixed causal return filters. -/
def term (C : Cascade) (u : Input 1) (t : ℝ) : ℝ :=
  fourOrdered (C.poles (C.sourcePrefix u)) (C.insertions (C.sourcePrefix u) u) t

theorem readout_eq_term (C : Cascade) (u : Input 1) (t : ℝ≥0) :
    C.unit.readout (C.trajectory u t) = C.term u t := by
  rw [C.readout_eq_fourOrdered]
  exact ordered_agreement (C.poles_eq u 3) (C.insertions_eq u 3)
    (ordered_agreement (C.poles_eq u 2) (C.insertions_eq u 2)
      (ordered_agreement (C.poles_eq u 1) (C.insertions_eq u 1)
        (ordered_agreement (C.poles_eq u 0) (C.insertions_eq u 0) (fun _ _ => rfl)))) t t.coe_nonneg

end Cascade
end PredictiveMemory.BPhysical
