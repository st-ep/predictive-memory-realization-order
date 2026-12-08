import PredictiveMemory.BUpperCoarseSlot
import PredictiveMemory.BUpperPrestartSlot
import PredictiveMemory.BUpperTransferSlot

/-! Holding, erasing and the speed of coarse and detailed words along the
actual one-input recorder trajectory. -/
noncomputable section
open Set Metric MeasureTheory Real
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

abbrev WordPath {q B D h : ℕ} (phase : ℝ → Control h) (R : ℝ)
    (gate decay : Control h → State (registerCount q B D))
    (mom : Control h × State (registerCount q B D) → State D)
    (summary : Control h × State (registerCount q B D) → State (registerCount q B D))
    (u : Input 1) (z₀ : State (registerCount q B D)) (T : ℝ≥0) (X : ℝ → State (registerCount q B D)) :=
  MeasurableODE.Path (fun s x => recorderVelocity phase R (wordForcing gate mom summary) decay s x
    ((inputRep u).val s)) z₀ T X

namespace WordPath
variable {q B D h : ℕ} {phase : ℝ → Control h} {R : ℝ}
  {gate decay : Control h → State (registerCount q B D)}
  {mom : Control h × State (registerCount q B D) → State D}
  {summary : Control h × State (registerCount q B D) → State (registerCount q B D)}
  {u : Input 1} {z₀ : State (registerCount q B D)} {T : ℝ≥0} {X : ℝ → State (registerCount q B D)}
  (hx : WordPath phase R gate decay mom summary u z₀ T X)

include hx in
theorem held (i : Fin (registerCount q B D)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hoff : ∀ s ∈ Icc a b, gate (phase s) i=0 ∧ decay (phase s) i=0) : X b i=X a i := by
  have H := (onCell_coord i (Upper.onCell_of_path hx ha hab hb)).congr_field (g:=fun _ => 0) hab (by
    intro s hs
    change gate (phase s) i * _ * _ - decay (phase s) i * _ = _
    rw [(hoff s hs).1,(hoff s hs).2]; ring)
  simpa using H.eqn b (right_mem_Icc.mpr hab)

include hx in
theorem erased (i : Fin (registerCount q B D)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (ρ : ℝ → ℝ) (hc : Continuous ρ)
    (hoff : ∀ s ∈ Icc a b, gate (phase s) i=0 ∧ decay (phase s) i=ρ s) :
    X b i=exp (-(∫ s in a..b, ρ s))*X a i := by
  have H := (onCell_coord i (Upper.onCell_of_path hx ha hab hb)).congr_field
    (g:=fun s => (-ρ s) • (X s i - (0:ℝ))) hab (by
      intro s hs
      change gate (phase s) i * _ * _ - decay (phase s) i * _ = _
      rw [(hoff s hs).1,(hoff s hs).2]; simp)
  simpa using Upper.idle_reset (I:=(0:ℝ)) hab ρ hc H

include hx in
theorem unit_erase (i : Fin (registerCount q B D)) {a b K : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (ρ : ℝ → ℝ) (hc : Continuous ρ) (hmass : (∫ s in a..b,ρ s)=1)
    (hoff : ∀ s ∈ Icc a b, gate (phase s) i=0 ∧ decay (phase s) i=K*ρ s) :
    |X b i|=exp (-K)*|X a i| := by
  rw [erased hx i ha hab hb (fun s => K*ρ s) (continuous_const.mul hc) hoff,intervalIntegral.integral_const_mul,
    hmass,mul_one,abs_mul,abs_of_pos (exp_pos _)]

/-- Every data row reads a bounded moment, one, zero, or a clipped data
coordinate. The size and speed of the permanent summaries play no role. -/
theorem data_source_bound (hR : 1 ≤ R) (i : RegisterIndex q B D)
    (hi : ∀ j, registerSource i ≠ RegisterSource.transfer j)
    (t : ℝ) (hm : ∀ k, |mom (phase t,clipRegister R (X t)) k| ≤ 1) :
    |(registerSource i).eval (clipRegister R (X t)) (mom (phase t,clipRegister R (X t)))
      (summary (phase t,clipRegister R (X t)))| ≤ R := by
  cases H : registerSource i with
  | zero => simpa [RegisterSource.eval] using (zero_le_one.trans hR)
  | one => simpa [RegisterSource.eval] using hR
  | previous j =>
    exact (norm_le_pi_norm (clipRegister R (X t)) j).trans (clipRegister_bound (zero_le_one.trans hR) _)
  | moment k => exact (hm k).trans hR
  | transfer j => exact False.elim (hi j H)

theorem coarse_source {j : CoarseSlot B} {w : WordAddress q} (l : Fin (registerCount q B D)) :
    registerSource (.inl (j,w)) ≠ RegisterSource.transfer l := by
  simp only [registerSource]; split <;> simp_all only [ne_eq,reduceCtorEq,not_false_eq_true]
  split <;> simp

theorem detail_source {j : DetailSlot B} {k : Fin D} {w : WordAddress q} (l : Fin (registerCount q B D)) :
    registerSource (.inr (.inl (j,k,w))) ≠ RegisterSource.transfer l := by
  simp only [registerSource]; split <;> simp

include hx in
/-- A direct speed bound on a whole group, including its inactive cell
slots. Each running coarse or detailed coordinate has this bound and so
does its clipped readout. -/
theorem data_speed (hR : 1 ≤ R) (i : RegisterIndex q B D)
    (hi : ∀ j, registerSource i ≠ RegisterSource.transfer j)
    {a b C : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hm : ∀ s ∈ Icc a b, ∀ k, |mom (phase s,clipRegister R (X s)) k| ≤ 1)
    (hgate : ∀ s ∈ Icc a b, |gate (phase s) (registerAddress i)| ≤ C ∧ decay (phase s) (registerAddress i)=0) :
    |X b (registerAddress i)-X a (registerAddress i)| ≤ (C*R)*(b-a) := by
  let F := fun s => recorderVelocity phase R (wordForcing gate mom summary) decay s (X s) ((inputRep u).val s) (registerAddress i)
  have H := onCell_coord (registerAddress i) (Upper.onCell_of_path hx ha hab hb)
  have bound s (hs : s ∈ uIoc a b) : ‖F s‖ ≤ C*R := by
    have hs' : s ∈ Icc a b := by rw [uIoc_of_le hab] at hs; exact Ioc_subset_Icc_self hs
    have hg := hgate s hs'
    change |gate (phase s) (registerAddress i) * signedLetter (registerLetter (registerAddress.symm (registerAddress i))) _ * _ -
      decay (phase s) (registerAddress i)*_| ≤ _
    rw [hg.2,zero_mul,sub_zero,abs_mul,abs_mul,Equiv.symm_apply_apply]
    have hL := signedLetter_bounds (registerLetter i) ((inputRep u).val s)
    rw [abs_of_nonneg hL.1]
    apply mul_le_mul _ (data_source_bound hR i hi s (hm s hs')) (abs_nonneg _) ((abs_nonneg _).trans hg.1)
    exact (mul_le_of_le_one_right (abs_nonneg _) hL.2).trans hg.1
  have he : X b (registerAddress i) - X a (registerAddress i) = ∫ s in a..b, F s :=
    sub_eq_iff_eq_add.mpr (by simpa [add_comm] using H.eqn b (right_mem_Icc.mpr hab))
  rw [he]
  simpa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] using intervalIntegral.norm_integral_le_of_norm_le_const bound

include hx in
theorem clipped_data_speed (hR : 1 ≤ R) (i : RegisterIndex q B D)
    (hi : ∀ j, registerSource i ≠ RegisterSource.transfer j)
    {a b C : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hm : ∀ s ∈ Icc a b, ∀ k, |mom (phase s,clipRegister R (X s)) k| ≤ 1)
    (hgate : ∀ s ∈ Icc a b, |gate (phase s) (registerAddress i)| ≤ C ∧ decay (phase s) (registerAddress i)=0) :
    |clipRegister R (X b) (registerAddress i)-clipRegister R (X a) (registerAddress i)| ≤ (C*R)*(b-a) := by
  apply le_trans _ (data_speed hx hR i hi ha hab hb hm hgate)
  simpa [Real.dist_eq,scalarClip,clipRegister] using
    (scalarClip_lip R).dist_le_mul (X b (registerAddress i)) (X a (registerAddress i))

end WordPath
end PredictiveMemory.Cubic
