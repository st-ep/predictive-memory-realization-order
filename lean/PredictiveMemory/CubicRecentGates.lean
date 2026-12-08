import PredictiveMemory.CubicAddressCut
import PredictiveMemory.CubicOldHistory

/-! Stability of every spatial gate on the common future. All factors at
shared parent labels see the same translated address. -/
noncomputable section
open Real Set BigOperators
open scoped NNReal
namespace PredictiveMemory.CubicExperiment.ScoreDesign
variable {k S : ℕ}

theorem mul_change (a b u v : ℝ) :
    |a*b-u*v| ≤ |a-u| * |b| + |u| * |b-v| := by
  rw [show a*b-u*v = (a-u)*b+u*(b-v) by ring]
  simpa only [abs_mul] using abs_add_le ((a-u)*b) (u*(b-v))

/-- Product perturbation for independently labelled factors, including
the signed velocity insertions. -/
theorem prod_change {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {A E : ℝ}
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hf : ∀ i, |f i| ≤ A) (hg : ∀ i, |g i| ≤ A)
    (hd : ∀ i, |f i-g i| ≤ E) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ (A+1)^s.card * E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hE]
  | @insert i s hi ih =>
    have hprod : |∏ a ∈ s, f a| ≤ (A+1)^s.card := by
      rw [Finset.abs_prod]
      simpa using Finset.prod_le_prod (s:=s) (fun j _ => abs_nonneg (f j)) (fun j _ => (hf j).trans (by linarith : A ≤ A+1))
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi]
    apply (mul_change ..).trans
    apply (add_le_add (mul_le_mul (hd i) hprod (abs_nonneg _) hE)
      (mul_le_mul (hg i) ih (abs_nonneg _) hA)).trans_eq
    ring

def shiftArm (T : ℝ) (x : ArmTimes k) : ArmTimes k := fun i => T+x i

def gateChange (k : ℕ) (K X : ℝ) : ℝ := 2*((1:ℝ)+1)^(k+2) * (6*(K+1)*X) + 2

theorem label_change (D : ScoreDesign k S) (T : ℝ≥0) (a : Past 1 T) (v : Input 1) (l : Fin S)
    (lane : ℝ) (q : Fin (2*k+1)) (x : ArmTimes k) {m K X : ℝ} (hm : 0 ≤ m)
    (recent : ∀ j, m ≤ x j) (hK : 0 ≤ K) (hX : 1 ≤ X)
    (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1)
    (hl : ∀ p q : ℝ, |D.bell p-D.bell q| ≤ K*|p-q|)
    (width : ∀ j ≤ k, 1/D.width j ≤ X) (vwidth : 1/D.velocityWidth ≤ X) :
    |D.label (concat T a v) l lane (shiftArm T x) q-D.label v l lane x q| ≤
      gateChange k K X * exp (-m) := by
  let w := concat T a v
  let E := exp (-m)
  have he : 0 ≤ E := (exp_pos _).le
  have hp (i) : |position w (T+x i)-position v (x i)| ≤ (3/2)*E :=
    (address_after_cut T a v (hm.trans (recent i))).1.trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (neg_le_neg (recent i))) (by norm_num))
  have hv (i) : |velocity w (T+x i)-velocity v (x i)| ≤ E :=
    (address_after_cut T a v (hm.trans (recent i))).2.trans (exp_le_exp.mpr (neg_le_neg (recent i)))
  let e := 6*(K+1)*X*E
  have he₀ : 0 ≤ e := by unfold e; positivity
  have one {s t w₀ : ℝ} (hw : 0 < w₀) (hX' : 1/w₀ ≤ X) (h : |s-t| ≤ 5*E) :
      |D.bell (s/w₀)-D.bell (t/w₀)| ≤ e := by
    apply (hl ..).trans
    rw [← sub_div,abs_div,abs_of_pos hw,div_eq_mul_one_div]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul h hX' (by positivity) (by positivity)) hK).trans
    unfold e
    nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ X by linarith) he) (show 0 ≤ K+6 by linarith)]
  let higher := fun (u : Input 1) (z : ArmTimes k) (i : Fin k) =>
    if 2*(i.val+1) ≤ q.val then
      D.bell ((position u (z q) -
        (position u (atLabel z (2*i.val))+velocity u (atLabel z (2*i.val))-velocity u (atLabel z (2*i.val+1))) -
        (D.center l (i.val+1) q-D.marker l i.val))/D.width (i.val+1))
    else 1
  let factors := fun (u : Input 1) (z : ArmTimes k) => Fin.cons (α := fun _ : Fin (k+2) => ℝ)
    (D.bell ((position u (z q)-D.center l 0 q)/D.width 0))
    (Fin.cons (α := fun _ : Fin (k+1) => ℝ) (D.bell ((velocity u (z q)-lane)/D.velocityWidth)) (higher u z))
  have bounded (u : Input 1) (z : ArmTimes k) (i : Fin (k+2)) : factors u z i ∈ Icc (0:ℝ) 1 := by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun b => ?_) j) i
    · simpa [factors] using hB ((position u (z q)-D.center l 0 q)/D.width 0)
    · simpa [factors] using hB ((velocity u (z q)-lane)/D.velocityWidth)
    · simp only [factors,Fin.cons_succ,higher]
      split_ifs
      · exact hB _
      · exact ⟨zero_le_one,le_rfl⟩
  have err (i : Fin (k+2)) : |factors w (shiftArm T x) i - factors v x i| ≤ e := by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun b => ?_) j) i
    · apply one (D.width_pos 0 (Nat.zero_le _)) (width 0 (Nat.zero_le _))
      simp only [shiftArm,sub_sub_sub_cancel_right]
      linarith [hp q]
    · apply one D.velocityWidth_pos vwidth
      simp only [shiftArm,sub_sub_sub_cancel_right]
      linarith [hv q]
    · simp only [factors,Fin.cons_succ,higher]
      split_ifs with h
      · apply one (D.width_pos _ (by omega)) (width _ (by omega))
        let r : Fin (2*k+1) := ⟨(2*b.val)%(2*k+1),Nat.mod_lt _ (by omega)⟩
        let z : Fin (2*k+1) := ⟨(2*b.val+1)%(2*k+1),Nat.mod_lt _ (by omega)⟩
        have a := hp q
        have b₁ := hp r
        have b₂ := hv r
        have b₃ := hv z
        rw [abs_le] at a b₁ b₂ b₃ ⊢
        dsimp only [shiftArm,atLabel,r,z] at *
        constructor <;> linarith [a.1,a.2,b₁.1,b₁.2,b₂.1,b₂.2,b₃.1,b₃.2]
      · simpa using he₀
  let flow := fun (u : Input 1) (z : ArmTimes k) => if q.val < 2*k then 2*velocity u (z q) else 1
  have decomp (u : Input 1) (z : ArmTimes k) : D.label u l lane z q = (∏ i, factors u z i)*flow u z := by
    simp only [label,factors,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,higher,flow]
    ring
  have f₂ : |flow w (shiftArm T x)| ≤ 2 := by
    unfold flow shiftArm; split_ifs
    · obtain ⟨p,s⟩ := address_bounds w (add_nonneg T.2 (hm.trans (recent q)))
      unfold velocity
      rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      have total := (abs_sub (secondAddress w ((T:ℝ)+x q)) (firstAddress w ((T:ℝ)+x q))).trans (add_le_add s p)
      exact (mul_le_mul_of_nonneg_left total (by norm_num : 0 ≤ (2:ℝ))).trans_eq (by norm_num)
    · norm_num
  have df : |flow w (shiftArm T x)-flow v x| ≤ 2*E := by
    unfold flow shiftArm
    split_ifs
    · rw [← mul_sub,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      exact mul_le_mul_of_nonneg_left (hv q) (by norm_num)
    · simp [he]
  have absF (u : Input 1) (z : ArmTimes k) (i) : |factors u z i| ≤ 1 := by
    rw [abs_of_nonneg (bounded u z i).1]; exact (bounded u z i).2
  have F₁ : |∏ i, factors v x i| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => absF v x i)
  have grad := prod_change Finset.univ _ _ zero_le_one he₀ (absF w (shiftArm T x)) (absF v x) err
  simp only [Finset.card_univ,Fintype.card_fin] at grad
  rw [decomp,decomp]
  apply (mul_change ..).trans
  apply (add_le_add (mul_le_mul grad f₂ (abs_nonneg _) (by positivity))
    (mul_le_mul F₁ df (abs_nonneg _) zero_le_one)).trans_eq
  dsimp [gateChange,e,E]; ring

end PredictiveMemory.CubicExperiment.ScoreDesign
