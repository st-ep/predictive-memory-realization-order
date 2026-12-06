import PredictiveMemory.Consequences
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Restart an actual Carathéodory trajectory at a deterministic cut. These results
concern the bounded measurable input quotient in `Model`, including concatenation. -/

noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology
namespace PredictiveMemory.LowerPulse

/-- A solution's increments on any subinterval, using the specified raw input. -/
theorem raw_increment {n m : ℕ} {F : State n → Control m → State n}
    {w : RawInput m} {x : ℝ → State n} (hs : Solves F (inputOf w) x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    let f := fun t => F (x t) (w.val t)
    IntervalIntegrable f volume a b ∧ x b = x a + ∫ t in a..b, f t := by
  let f := fun t => F (x t) (w.val t)
  let f' := fun t => F (x t) ((inputRep (inputOf w)).val t)
  have hraw : (inputRep (inputOf w)).val =ᵐ[volume.restrict (Ici 0)] w.val := Quotient.mk_out (s := inputSetoid m _) _
  have heq : f' =ᵐ[volume.restrict (Ici 0)] f := hraw.mono fun t h => by simp [f',f,h]
  have eq_t (t : ℝ) (ht : 0 ≤ t) : IntervalIntegrable f volume 0 t ∧
      x t = x 0 + ∫ s in (0:ℝ)..t, f s := by
    have hh := hs ⟨t,ht⟩ t ⟨ht,le_rfl⟩
    have e := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Ici_self (a:=(0:ℝ)) (b:=t)) heq
    refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le ht).2 ((integrable_congr e).mp hh.1),?_⟩
    rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
    exact hh.2.trans (congrArg (x 0 + ·) (integral_congr_ae e))
  have h0b := eq_t b (ha.trans hab)
  have h0a := eq_t a ha
  have hI : IntervalIntegrable f volume a b := by
    apply h0b.1.mono_set
    rw [uIcc_of_le hab,uIcc_of_le (ha.trans hab)]
    exact Icc_subset_Icc_left ha
  refine ⟨hI,?_⟩
  change x b = x a + ∫ t in a..b, f t
  rw [h0b.2,h0a.2,add_assoc,intervalIntegral.integral_add_adjacent_intervals h0a.1 hI]

/-- After the cut the same path solves the equation for the original supplied future. -/
theorem solves_after_cut {n m : ℕ} {F : State n → Control m → State n} {x : ℝ → State n}
    {T : ℝ≥0} {a : Past m T} {v : Input m} (hx : Solves F (concat T a v) x) :
    Solves F v (fun t => x (t+T)) := by
  intro S t ht
  let f := fun b => F (x b) ((concatRaw T a v).val b)
  have hi := raw_increment (w:=concatRaw T a v) hx T.2 (b:=t+T) (le_add_of_nonneg_left ht.1)
  have hshift : IntervalIntegrable (fun b => f (b+T)) volume 0 t := by
    simpa [f] using hi.1.comp_add_right (T:ℝ)
  have e : EqOn (fun b => f (b+T)) (fun b => F (x (b+T)) ((inputRep v).val b)) (Icc 0 t) := by
    intro b hb
    have h : ¬ b+(T:ℝ) < T := by linarith [hb.1]
    simp [f,concatRaw,Set.piecewise,h]
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).1 (hshift.congr
    (fun b hb => e ((show b ∈ Ioc 0 t from by simpa [uIoc_of_le ht.1] using hb) |> Ioc_subset_Icc_self))),?_⟩
  dsimp only
  rw [zero_add,integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1,
    ← intervalIntegral.integral_congr (by simpa [uIcc_of_le ht.1] using e),
    intervalIntegral.integral_comp_add_right,zero_add]
  exact hi.2

/-- Two finite paths of one normalized unit under the same input and same starting
state have equal endpoints. This is a consequence of the stated Euclidean contraction. -/
theorem unit_endpoint_unique {n m : ℕ} (U : NormalizedUnit n m) {u : Input m} {T : ℝ≥0}
    {x y : ℝ → State n} (h0 : x 0 = y 0) (hk : x 0 ∈ cube n)
    (hx : SolvesThrough U.field u x T) (hy : SolvesThrough U.field u y T) : x T = y T := by
  have h := U.contracts u x y 0 T (zero_le _) hk (h0 ▸ hk) hx hy
  change euclideanDist (x T) (y T) ≤ _ * euclideanDist (x 0) (y 0) at h
  simp only [h0,euclideanDist,sub_self,zero_pow (by decide : 2≠0),Finset.sum_const_zero,Real.sqrt_zero,mul_zero] at h
  ext i
  apply sub_eq_zero.mp
  have hi := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => (x T j-y T j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  by_contra he
  exact (Real.sqrt_pos.2 ((sq_pos_of_ne_zero he).trans_le hi)).not_ge h

/-- The state reached by a raw history, irrespective of how it is extended past the cut. -/
def reached {n m : ℕ} (U : NormalizedUnit n m) {T : ℝ≥0} (a : Past m T) : State n :=
  U.trajectory 0 (zero_mem_cube n) (inputOf (pastRep a)) T

theorem reached_mem {n m : ℕ} (U : NormalizedUnit n m) {T : ℝ≥0} (a : Past m T) : reached U a ∈ cube n :=
  U.invariant _ _ _ (U.initial .. ▸ zero_mem_cube n) (U.solves _ _ _ _)

/-- The value at the cut of the concatenated evolution uses only its past. -/
theorem concat_at_cut {n m : ℕ} (U : NormalizedUnit n m) (T : ℝ≥0) (a : Past m T) (v : Input m) :
    U.trajectory 0 (zero_mem_cube n) (concat T a v) T = reached U a := by
  let u := inputOf (pastRep a)
  have h1 : (inputRep (concat T a v)).val =ᵐ[volume.restrict (Ici 0)] (concatRaw T a v).val := Quotient.mk_out (s := inputSetoid m _) _
  have h2 : (inputRep u).val =ᵐ[volume.restrict (Ici 0)] (pastRep a).val := Quotient.mk_out (s := inputSetoid m _) _
  have h1' := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Ici_self (a:=(0:ℝ)) (b:=T)) h1
  have h2' := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Ici_self (a:=(0:ℝ)) (b:=T)) h2
  have e : (inputRep u).val =ᵐ[volume.restrict (Icc 0 (T:ℝ))] (inputRep (concat T a v)).val := by
    filter_upwards [h1',h2',ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=T)),
      ae_restrict_of_ae ((volume:Measure ℝ).ae_ne (T:ℝ))] with b hb1 hb2 hbt hne
    exact hb2.trans ((show (concatRaw T a v).val b = (pastRep a).val b by
      simp [concatRaw,Set.piecewise,lt_of_le_of_ne hbt.2 hne]).symm.trans hb1.symm)
  exact unit_endpoint_unique U ((U.initial ..).trans (U.initial ..).symm) (U.initial .. ▸ zero_mem_cube n)
    (U.solves _ _ _ _) ((U.solves 0 (zero_mem_cube n) u T).congr_input e)

/-- Exact flow restart at the handoff for the finite ensemble's actual locally analytic ODE. -/
theorem concat_state {n m : ℕ} (U : NormalizedUnit n m) (T : ℝ≥0) (a : Past m T) (v : Input m) (t : ℝ≥0) :
    U.trajectory 0 (zero_mem_cube n) (concat T a v) (T+t) = U.trajectory (reached U a) (reached_mem U a) v t := by
  let x := U.trajectory 0 (zero_mem_cube n) (concat T a v)
  let z := fun s : ℝ => x (s+T)
  have hz : z 0 = reached U a := by simpa [z,x] using concat_at_cut U T a v
  have hh := unit_endpoint_unique (T:=t) U (x:=z) (y:=U.trajectory (reached U a) (reached_mem U a) v)
    (hz.trans (U.initial ..).symm) (hz ▸ reached_mem U a) (solves_after_cut (U.solves _ _ _) t) (U.solves _ _ _ _)
  simpa [z,x,add_comm] using hh

theorem cutOutput_eq_weighted_future {n m : ℕ} (P : Ensemble n m) (T : ℝ≥0) (a : Past m T) (v : Input m) (t : ℝ≥0) :
    cutOutput P T a v t = ∑ i, P.weight i * (P.unit i).readout ((P.unit i).trajectory
      (reached (P.unit i) a) (reached_mem _ _) v t) := by simp only [cutOutput,output,NNReal.coe_add,concat_state]

end PredictiveMemory.LowerPulse
