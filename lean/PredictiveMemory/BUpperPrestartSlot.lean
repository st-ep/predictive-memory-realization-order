import PredictiveMemory.BUpperPrestart

/-! The zero word of the detailed recorder integrates the prestart chord
moments. Its endpoint discrepancy is precisely its residual at strip entry. -/
noncomputable section
open Set MeasureTheory Metric Finset
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

theorem averageAtoms_feature {N D : ℕ} (φ : Fin D → Fin N → ℝ) (χ : ℝ → ℝ) (p : ℝ → State N)
    {a b : ℝ} (hab : a ≤ b) (hχ : ContinuousOn χ (Icc a b)) (hp : ContinuousOn p (Icc a b)) (k : Fin D) :
    momentTable φ (averageAtoms χ p a b) k = ∫ s in a..b, χ s*momentTable φ (p s) k := by
  have hI i : IntervalIntegrable (fun s => χ s * p s i) volume a b :=
    (hχ.mul ((continuous_apply i).comp_continuousOn hp)).intervalIntegrable_of_Icc hab
  simp only [momentTable_apply,averageAtoms,←intervalIntegral.integral_const_mul,Finset.mul_sum]
  rw [←intervalIntegral.integral_finset_sum (fun i _ => (hI i).const_mul (φ k i))]
  exact intervalIntegral.integral_congr (fun s _ => Finset.sum_congr rfl fun i _ => by ring)

def prestartAddress {q B D : ℕ} (j : DetailSlot B) (k : Fin D) : Fin (registerCount q B D) :=
  detailAddress j k (encodeWord [] (Nat.zero_le q))

theorem prestart_slot {q B D h N : ℕ} (R : ℝ) (phase : ℝ → Control h)
    (gate decay : Control h → State (registerCount q B D))
    (mom : Control h × State (registerCount q B D) → State D)
    (summary : Control h × State (registerCount q B D) → State (registerCount q B D))
    (u : Input 1) (X : ℝ → State (registerCount q B D)) {z₀ : State (registerCount q B D)} {T : ℝ≥0}
    (hx : MeasurableODE.Path (fun s x => recorderVelocity phase R (wordForcing gate mom summary) decay s x ((inputRep u).val s)) z₀ T X)
    (j : DetailSlot B) (k : Fin D) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (χ : ℝ → ℝ) (hχ : ContinuousOn χ (Icc a b)) (φ : Fin D → Fin N → ℝ)
    (p : ℝ → State N) (hp : ContinuousOn p (Icc a b))
    (hsource : ∀ s ∈ Icc a b, mom (phase s,clipRegister R (X s)) k = momentTable φ (p s) k)
    (hgate : ∀ s ∈ Icc a b, gate (phase s) (prestartAddress j k) = χ s ∧ decay (phase s) (prestartAddress j k) = 0) :
    X b (prestartAddress j k) = X a (prestartAddress j k) + momentTable φ (averageAtoms χ p a b) k := by
  let i := prestartAddress (q:=q) j k
  let l := encodeWord (q:=q) [] (Nat.zero_le _)
  have hzero : addressLetter l = 0 := by apply Fin.ext; rfl
  have hs := onCell_coord i (Upper.onCell_of_path hx ha hab hb)
  have H := hs.congr_field (g:=fun s => χ s*momentTable φ (p s) k) hab (by
    intro s ht
    obtain ⟨hg,hd⟩ := hgate s ht
    change gate (phase s) i * signedLetter (registerLetter (registerAddress.symm i)) _ * _ - decay (phase s) i*X s i = _
    change gate (phase s) i = _ at hg
    change decay (phase s) i = _ at hd
    rw [hg,hd,zero_mul,sub_zero]
    have h₀ : (parentAddress l).val=0 := by simp [l,parentAddress,encodeWord,wordAddress]
    change χ s*signedLetter (registerLetter (registerAddress.symm (registerAddress (.inr (.inl (j,k,l)))))) _ * _ = _
    simp only [Equiv.symm_apply_apply,registerLetter,hzero,signedLetter,if_true,mul_one]
    have heq : registerAddress.symm i = (.inr (.inl (j,k,l))) := registerAddress.symm_apply_apply _
    rw [heq]
    simp only [registerSource,h₀,if_true,RegisterSource.eval,hsource s ht])
  rw [averageAtoms_feature φ χ p hab hχ hp]
  exact H.eqn b (right_mem_Icc.mpr hab)

end PredictiveMemory.Cubic
