import PredictiveMemory.UpperFormalWords
import PredictiveMemory.UpperBlockScheme
import PredictiveMemory.UpperFliess

/-! Linear online recording of the finite universal left-differentiation
matrices, acting on arbitrary initial cube features by a continuous readout. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped NNReal Topology BigOperators
namespace PredictiveMemory.Upper
namespace MatrixRecord

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev size (ι : Type*) [Fintype ι] := Fintype.card (ι × ι)

def pos (a b : ι) : Fin (size ι) := Fintype.equivFin (ι × ι) (a,b)

def entry (a b : ι) : State (size ι) →L[ℝ] ℝ := ContinuousLinearMap.proj (pos a b)

def identity (k : Fin (size ι)) : ℝ :=
  let ab := (Fintype.equivFin (ι × ι)).symm k
  if ab.1=ab.2 then 1 else 0

def step (S : ι → Multiset ι) : State (size ι) →L[ℝ] State (size ι) :=
  ContinuousLinearMap.pi fun k =>
    let ab := (Fintype.equivFin (ι × ι)).symm k
    msum (fun c => entry ab.1 c) (S ab.2)

theorem msum_apply {α : Type*} {d : ℕ} (q : Multiset α) (f : α → State d →L[ℝ] ℝ) (z : State d) :
    msum f q z = msum (fun a => f a z) q := by
  induction q using Multiset.induction_on with
  | empty => simp
  | cons a q ih => simp [ih]

omit [DecidableEq ι] in
theorem step_apply (S : ι → Multiset ι) (z : State (size ι)) (a b : ι) :
    step S z (pos a b) = msum (fun c => z (pos a c)) (S b) := by
  simp [step,pos,entry,msum_apply]

def covector (ω : ι → ℝ) (q : Multiset ι) : State (size ι) →L[ℝ] ℝ :=
  ∑ a, ω a • msum (fun c => entry a c) q

omit [DecidableEq ι] in
theorem covector_apply (ω : ι → ℝ) (q : Multiset ι) (z : State (size ι)) :
    covector ω q z = ∑ a, ω a * msum (fun c => z (pos a c)) q := by
  simp [covector,msum_apply,entry]

omit [DecidableEq ι] in
theorem step_dual (ω : ι → ℝ) (q : Multiset ι) (S : ι → Multiset ι) (z : State (size ι)) :
    covector ω q (step S z) = covector ω (q.bind S) z := by
  simp [covector_apply,step_apply,msum_bind]

theorem identity_dual (ω : ι → ℝ) (q : Multiset ι) : covector ω q (identity (ι:=ι)) = msum ω q := by
  induction q using Multiset.induction_on with
  | empty => simp [covector_apply]
  | cons a q ih =>
    simp [covector_apply] at ih
    simp [covector_apply, identity, pos, mul_add, Finset.sum_add_distrib, ←ih, mul_ite]

def operator {m : ℕ} (S : Fin (m+1) → ι → Multiset ι) (u : Control m) :
    State (size ι) →L[ℝ] State (size ι) := ∑j, channel u j • step (S j)

omit [DecidableEq ι] in
theorem regular {m : ℕ} (S : Fin (m+1) → ι → Multiset ι) : LocallyLipschitz (operator S) := by
  let F : State m → State (size ι) →L[ℝ] State (size ι) :=
    fun v => step (S 0) + ∑j : Fin m, v j • step (S j.succ)
  have hs : ContDiff ℝ 1 F := by dsimp [F]; fun_prop
  have he : operator S = F ∘ Subtype.val := by
    funext u
    simp [operator,F,Fin.sum_univ_succ,channel]
  rw [he]
  have hval : LipschitzWith 1 (Subtype.val : Control m → State m) := LipschitzWith.of_edist_le (by simp)
  exact hs.locallyLipschitz.comp hval.locallyLipschitz

def bound {m : ℕ} (S : Fin (m+1) → ι → Multiset ι) : ℝ≥0 := ∑j, ‖step (S j)‖₊

omit [DecidableEq ι] in
theorem norm_bound {m : ℕ} (S : Fin (m+1) → ι → Multiset ι) (u : Control m) :
    ‖operator S u‖ ≤ bound S := by
  apply (norm_sum_le _ _).trans
  simp only [bound,NNReal.coe_sum,coe_nnnorm]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (channel_bound _ _)

theorem exists_record {m : ℕ} (S : Fin (m+1) → ι → Multiset ι) (u : Input m) :
    ∃ z, z 0 = identity (ι:=ι) ∧ Solves (fun x v => operator S v x) u z := by
  apply MeasurableODE.exists_solves _ (((regular S).continuous.comp continuous_snd).clm_apply
    continuous_fst) (bound S) _ _ u
  intro v
  exact (operator S v).lipschitz.weaken (by exact_mod_cast norm_bound S v)

omit [DecidableEq ι] in
theorem covector_integral {m : ℕ} (S : Fin (m+1) → ι → Multiset ι)
    {u : Input m} {z : ℝ → State (size ι)} (h : Solves (fun x v => operator S v x) u z)
    (ω : ι → ℝ) (q : Multiset ι) (t : ℝ≥0) :
    covector ω q (z t) = covector ω q (z 0) + ∑ j, ∫s in (0:ℝ)..t,
      channel ((inputRep u).val s) j * covector ω (q.bind (S j)) (z s) := by
  let f := fun s => operator S ((inputRep u).val s) (z s)
  obtain ⟨hi,he⟩ := h t t ⟨t.2,le_rfl⟩
  have hI : IntervalIntegrable f volume 0 t := (intervalIntegrable_iff_integrableOn_Icc_of_le t.coe_nonneg).mpr hi
  have hc : ContinuousOn z (uIcc (0:ℝ) t) := by
    rw [uIcc_of_le t.coe_nonneg]
    exact Replay.solves_continuousOn (h t)
  have hJ (j : Fin (m+1)) : IntervalIntegrable (fun s => channel ((inputRep u).val s) j * covector ω (q.bind (S j)) (z s)) volume 0 t := channel_mul_integrable u j
    (((covector ω (q.bind (S j))).continuous.comp_continuousOn hc).intervalIntegrable)
  have ht : z t = z 0 + ∫s in (0:ℝ)..t, f s := by
    simpa [intervalIntegral.integral_of_le t.coe_nonneg, integral_Icc_eq_integral_Ioc, f] using he
  rw [ht, map_add, ←(covector ω q).intervalIntegral_comp_comm hI, ←intervalIntegral.integral_finset_sum (fun j _ => hJ j)]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  simp [f,operator,ContinuousLinearMap.sum_apply,map_sum,step_dual]

end MatrixRecord
end PredictiveMemory.Upper
