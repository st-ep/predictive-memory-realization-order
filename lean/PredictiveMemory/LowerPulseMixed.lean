import PredictiveMemory.LowerPulseInterpolation
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Data.Fintype.Perm

/-! The Boolean subset cancellation underlying the removable mixed difference quotient
for a holomorphic word in q independent pulse times. -/

noncomputable section
open Set Metric Filter Finset
open scoped Topology
namespace PredictiveMemory.LowerPulse

/-- Möbius cancellation on the subsets of labeled pulse slots. -/
theorem subset_cancellation {m q : ℕ} (a : Fin m → Fin q) :
    (∑ I : Finset (Fin q), if ∀ j, a j ∈ I then (-1:ℂ)^(q-I.card) else 0) =
      if Function.Surjective a then 1 else 0 := by
  classical
  by_cases ha : Function.Surjective a
  · have he (I : Finset (Fin q)) : (∀ j, a j ∈ I) ↔ I = Finset.univ := by
      refine ⟨fun h => Finset.eq_univ_of_forall fun i => ?_,fun h _ => by simp [h]⟩
      obtain ⟨j,rfl⟩ := ha i
      exact h j
    simp [he,ha]
  · obtain ⟨j,hj⟩ : ∃ j, ∀ i, a i ≠ j := by simpa [Function.Surjective] using ha
    rw [if_neg ha,← Finset.powerset_univ]
    let s := (univ : Finset (Fin q)).erase j
    have hjs : j ∉ s := notMem_erase _ _
    have hu : (univ : Finset (Fin q)) = insert j s := (insert_erase (mem_univ _)).symm
    rw [hu,sum_powerset_insert hjs,←sum_add_distrib]
    refine sum_eq_zero fun I hI => ?_
    have hji : j ∉ I := fun hjI => hjs (mem_powerset.mp hI hjI)
    have hi : I.card < q := by
      have hh : I ≠ Finset.univ := fun h => by apply hji; simp [h]
      have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hh)
      simpa using hlt
    have he : (∀ i, a i ∈ insert j I) ↔ ∀ i, a i ∈ I := by simp [hj]
    simp only [he,card_insert_of_notMem hji]
    by_cases h : ∀ i, a i ∈ I
    · rw [if_pos h,if_pos h]
      rw [show q-I.card = (q-(I.card+1))+1 by omega,pow_succ]; ring
    · simp [h]

def direction {q : ℕ} (I : Finset (Fin q)) : Fin q → ℂ :=
  fun i => if i ∈ I then 1 else 0

/-- Only surjective selections of the coordinate directions survive. For order
below q the right-hand side is empty, and at order q these are the permutations. -/
theorem alternating_multilinear {m q : ℕ}
    (L : ContinuousMultilinearMap ℂ (fun _ : Fin m => Fin q → ℂ) ℂ) :
    ∑ I : Finset (Fin q), (-1:ℂ)^(q-I.card) * L (fun _ => direction I) =
      ∑ a : Fin m → Fin q, if Function.Surjective a then
        L (fun j => Pi.single (a j) 1) else 0 := by
  classical
  have expand (I : Finset (Fin q)) :
      L (fun _ => direction I) = ∑ a : Fin m → Fin q,
        (if ∀ j, a j ∈ I then L (fun j => Pi.single (a j) 1) else 0) := by
    let v := fun (j : Fin q) => (if j ∈ I then (1:ℂ) else 0) • (Pi.single j (1:ℂ) : Fin q → ℂ)
    have he : direction I = ∑ j, v j := by
      ext j
      rw [Finset.sum_apply,Finset.sum_eq_single j]
      · by_cases hj : j ∈ I <;> simp [v,direction,hj]
      · intro b _ hbj
        by_cases hb : b ∈ I <;> simp [v,hb,Pi.single_eq_of_ne hbj.symm]
      · simp
    rw [he]
    have h := L.toMultilinearMap.map_sum (fun (_ : Fin m) (j : Fin q) => v j)
    rw [show L (fun _ : Fin m => ∑ j, v j) = ∑ a : Fin m → Fin q, L (fun i => v (a i)) from h]
    apply sum_congr rfl; intro a _
    dsimp [v]
    rw [L.map_smul_univ]
    by_cases ha : ∀ j, a j ∈ I
    · simp [ha]
    · obtain ⟨j,hj⟩ : ∃ j, a j ∉ I := by simpa using ha
      rw [if_neg ha,prod_eq_zero (mem_univ j) (if_neg hj),zero_smul]
  simp_rw [expand,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro a _
  calc
    _ = (∑ I : Finset (Fin q), if ∀ j, a j ∈ I then (-1:ℂ)^(q-I.card) else 0) *
          L (fun j => Pi.single (a j) 1) := by
      rw [sum_mul]
      apply sum_congr rfl; intro I _
      by_cases h : ∀ j, a j ∈ I <;> simp [h]
    _ = _ := by rw [subset_cancellation]; split_ifs <;> simp

theorem alternating_multilinear_zero {m q : ℕ} (hm : m < q)
    (L : ContinuousMultilinearMap ℂ (fun _ : Fin m => Fin q → ℂ) ℂ) :
    ∑ I : Finset (Fin q), (-1:ℂ)^(q-I.card) * L (fun _ => direction I) = 0 := by
  rw [alternating_multilinear]
  apply sum_eq_zero; intro a _
  apply if_neg
  intro ha
  have h := Fintype.card_le_of_surjective a ha
  simp only [Fintype.card_fin] at h
  omega


def ray {q : ℕ} (I : Finset (Fin q)) : ℂ →L[ℂ] (Fin q → ℂ) :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (direction I)

def subsetNumerator {q : ℕ} (F : (Fin q → ℂ) → ℂ) (z : ℂ) : ℂ :=
  ∑ I : Finset (Fin q), (-1:ℂ)^(q-I.card) * F (ray I z)

private theorem numerator_deriv {q : ℕ} {F : (Fin q → ℂ) → ℂ} {U : Set (Fin q → ℂ)}
    (hU : IsOpen U) (h0 : 0 ∈ U) (hF : AnalyticOnNhd ℂ F U) (m : ℕ) :
    iteratedDeriv m (subsetNumerator F) 0 =
      ∑ I : Finset (Fin q), (-1:ℂ)^(q-I.card) *
        iteratedFDeriv ℂ m F 0 (fun _ => direction I) := by
  have ha (I : Finset (Fin q)) : AnalyticAt ℂ (F ∘ ray I) 0 :=
    (hF _ (by simpa using h0)).comp ((ray I).analyticAt _)
  unfold subsetNumerator
  rw [iteratedDeriv_fun_sum (n:=m) (I:=Finset.univ)
    (f:=fun (I : Finset (Fin q)) (z:ℂ) => (-1:ℂ)^(q-I.card)*F (ray I z))
    (fun I _ => contDiffAt_const.mul (ha I).contDiffAt)]
  apply sum_congr rfl; intro I _
  rw [iteratedDeriv_const_mul_field]
  congr 1
  let g := ray I
  have hu := hU.preimage g.continuous
  have hz : g 0 ∈ U := by simpa using h0
  have H := g.iteratedFDerivWithin_comp_right (n:=(m:ℕ)) (hF.contDiffOn hU.uniqueDiffOn)
    hU.uniqueDiffOn hu.uniqueDiffOn hz (i:=m) le_rfl
  rw [iteratedFDerivWithin_of_isOpen m hu hz,iteratedFDerivWithin_of_isOpen m hU hz] at H
  change iteratedDeriv m (F ∘ g) 0 = _
  rw [iteratedDeriv_eq_iteratedFDeriv,H]
  simp [g,ray]

theorem numerator_top_deriv {q : ℕ} {F : (Fin q → ℂ) → ℂ} {U : Set (Fin q → ℂ)}
    (hU : IsOpen U) (h0 : 0 ∈ U) (hF : AnalyticOnNhd ℂ F U) :
    iteratedDeriv q (subsetNumerator F) 0 = (q.factorial:ℂ)*
      iteratedFDeriv ℂ q F 0 (fun j => Pi.single j 1) := by
  classical
  rw [numerator_deriv hU h0 hF,alternating_multilinear]
  let f := iteratedFDeriv ℂ q F 0 (fun j => Pi.single j 1)
  have hcount : Fintype.card {a : Fin q → Fin q // Function.Surjective a} = q.factorial := by
    let e : {a : Fin q → Fin q // Function.Surjective a} ≃ Equiv.Perm (Fin q) :=
      { toFun := fun a => Equiv.ofBijective a.val a.property.bijective_of_finite
        invFun := fun a => ⟨a,a.surjective⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => Equiv.ext (fun _ => rfl) }
    simpa [Fintype.card_perm] using Fintype.card_congr e
  have hsym (a : Fin q → Fin q) (h : Function.Surjective a) :
      iteratedFDeriv ℂ q F 0 (fun j => Pi.single (a j) 1) = f :=
    (hF _ h0).contDiffAt.iteratedFDeriv_comp_perm (fun j => Pi.single j 1)
      (Equiv.ofBijective a h.bijective_of_finite)
  calc
    _ = ∑ a : Fin q → Fin q, if Function.Surjective a then f else 0 := by
      apply sum_congr rfl; intro a _
      by_cases h : Function.Surjective a <;> simp [h,hsym]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [← Fintype.card_subtype,hcount,f]


/-- The alternating q-variable difference divided by z^q has a removable
singularity, and its value there is the derivative once in each pulse time. -/
theorem mixed_quotient {q : ℕ} {F : (Fin q → ℂ) → ℂ} {U : Set (Fin q → ℂ)} {r : ℝ}
    (hU : IsOpen U) (h0 : 0 ∈ U) (hF : AnalyticOnNhd ℂ F U)
    (hmaps : ∀ I z, z ∈ closedBall (0:ℂ) r → ray I z ∈ U) :
    ∃ g : ℂ → ℂ, DiffContOnCl ℂ g (ball 0 r) ∧
      g 0 = iteratedFDeriv ℂ q F 0 (fun j => Pi.single j 1) ∧
      ∀ z ≠ 0, g z = (z^q)⁻¹ * subsetNumerator F z := by
  have hN (z : ℂ) (hz : ∀ I, ray I z ∈ U) : AnalyticAt ℂ (subsetNumerator F) z := by
    apply Finset.analyticAt_fun_sum
    intro I _
    exact analyticAt_const.mul ((hF _ (hz I)).comp ((ray I).analyticAt _))
  have ha := hN 0 (by simpa using (fun _ : Finset (Fin q) => h0))
  obtain ⟨H,hH,hEq⟩ := ha.exists_eq_sum_add_pow_mul (q+1)
  let d := iteratedFDeriv ℂ q F 0 (fun j => Pi.single j 1)
  let g := fun z : ℂ => d + z * H z
  have hlow (i : ℕ) (hi : i < q) : iteratedDeriv i (subsetNumerator F) 0 = 0 := by
    rw [numerator_deriv hU h0 hF,alternating_multilinear_zero hi]
  have hfact (z : ℂ) : subsetNumerator F z = z^q*g z := by
    have h := hEq z
    rw [sum_range_succ,sum_eq_zero (fun i hi => by rw [hlow i (mem_range.mp hi),smul_zero]),
      zero_add,numerator_top_deriv hU h0 hF] at h
    dsimp [g,d]
    rw [h]
    simp only [smul_eq_mul,pow_succ]
    field_simp [show (q.factorial:ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero q]
  have hquot (z : ℂ) (hz : z ≠ 0) : g z = (z^q)⁻¹ * subsetNumerator F z := by
    rw [hfact,inv_mul_cancel_left₀ (pow_ne_zero q hz)]
  refine ⟨g,?_,by simp [g,d],hquot⟩
  apply DifferentiableOn.diffContOnCl
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  by_cases h : z = 0
  · subst z
    exact (analyticAt_const.add (analyticAt_id.mul hH)).differentiableAt
  · apply DifferentiableAt.congr_of_eventuallyEq (f:=fun w : ℂ => (w^q)⁻¹ * subsetNumerator F w)
    · exact ((differentiableAt_id.pow _).inv (pow_ne_zero _ h)).mul
        ((hN z (fun I => hmaps I z (closure_ball_subset_closedBall hz))).differentiableAt)
    · filter_upwards [eventually_ne_nhds h] with w hw using hquot w hw

/-- Mixed derivative of the actual analytic pulse-word endpoint, recovered entirely
from positive scalar durations and zero-duration omissions. -/
theorem mixed_forward_pulses {q : ℕ} {F : (Fin q → ℂ) → ℂ} {U : Set (Fin q → ℂ)} {r s M : ℝ}
    (hU : IsOpen U) (h0 : 0 ∈ U) (hF : AnalyticOnNhd ℂ F U)
    (hmaps : ∀ I z, z ∈ closedBall (0:ℂ) r → ray I z ∈ U)
    (hr : 0 < r) (hs : 0 < s) (hM : 0 ≤ M) (n : ℕ) (hn : n*s < r)
    (hb : ∀ I z, z ∈ sphere (0:ℂ) r → ‖F (ray I z)‖ ≤ M) :
    ‖iteratedFDeriv ℂ q F 0 (fun j => Pi.single j 1) -
      ∑ k ∈ range n, ∑ I : Finset (Fin q), (pulseWeight n q s k I : ℂ) *
        F (ray I (((k+1:ℕ):ℂ)*s))‖ ≤ 2^n * (((2/r)^q*M)*(n*s/r)^n/(1-n*s/r)) := by
  obtain ⟨g,hg,hval,hquot⟩ := mixed_quotient hU h0 hF hmaps
  rw [← hval]
  exact positive_pulse_recovery q n (fun I z => F (ray I z)) g hr hs hM hn hg hquot hb

end PredictiveMemory.LowerPulse
