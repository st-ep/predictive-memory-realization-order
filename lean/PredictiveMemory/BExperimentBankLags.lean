import PredictiveMemory.BExperimentBankSum

/-! Separation of physical moving slots and the delay estimates on all
off-diagonal write/read cycle pairs. The event times range over full cycles. -/
noncomputable section
open Real Set
namespace PredictiveMemory.CubicExperiment.Calendar

private theorem slot_end_le {J : ℕ} (i : Fin J) {P : ℝ} (hP : 4 < P) :
    (i.val:ℝ)*P+4 ≤ (J:ℝ)*P := by
  have h : (i.val:ℝ)+1 ≤ J := by exact_mod_cast i.isLt
  have hn := mul_le_mul_of_nonneg_right h (show 0 ≤ P by linarith)
  rw [add_mul,one_mul] at hn
  exact (add_le_add le_rfl hP.le).trans hn

theorem unique_clock_slot {R J : ℕ} {P H t : ℝ} (hP : 4 < P) (hH : 0 < H)
    (b b' : Fin R) (i i' : Fin J)
    (h : t-slotTime J P H b i ∈ Icc (0:ℝ) 4) (h' : t-slotTime J P H b' i' ∈ Icc (0:ℝ) 4) : b=b' ∧ i=i' := by
  have inc {b b' : Fin R} (h : b < b') : (b.val:ℝ)*blockLength J P H+(J:ℝ)*P < (b'.val:ℝ)*blockLength J P H := by
    have bn : (b.val:ℝ)+1 ≤ b'.val := by exact_mod_cast h
    have blk : 0 ≤ blockLength J P H := by unfold blockLength; positivity [show 0 ≤ P by linarith]
    have he := mul_le_mul_of_nonneg_right bn blk
    rw [add_mul,one_mul] at he
    exact (add_lt_add_right (show (J:ℝ)*P < blockLength J P H by unfold blockLength; linarith) _).trans_le he
  have base (i : Fin J) : 0 ≤ (i.val:ℝ)*P := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have beq : b=b' := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt|hlt
    · have he := inc hlt
      dsimp [slotTime] at h h'
      linarith [h.2,h'.1,slot_end_le i hP,base i']
    · have he := inc hlt
      dsimp [slotTime] at h h'
      linarith [h'.2,h.1,slot_end_le i' hP,base i]
  subst b'
  refine ⟨rfl,?_⟩
  by_contra hi
  dsimp [slotTime] at h h'
  rcases lt_or_gt_of_ne hi with hi | hi
  · have e : (i.val:ℝ)+1 ≤ i'.val := by exact_mod_cast hi
    nlinarith [mul_le_mul_of_nonneg_right e (show 0 ≤ P by linarith),h.2,h'.1]
  · have e : (i'.val:ℝ)+1 ≤ i.val := by exact_mod_cast hi
    nlinarith [mul_le_mul_of_nonneg_right e (show 0 ≤ P by linarith),h'.2,h.1]

def offsetCost {J : ℕ} (P : ℝ) (i j : Fin J) :=
  (16/P^4)*(if j < i then 1/((i.val-j.val:ℕ):ℝ)^4 else if i < j then 1/((j.val-i.val:ℕ):ℝ)^4 else 0)

theorem offset_sum {J : ℕ} {P : ℝ} (hP : 0 < P) (i : Fin J) :
    ∑ j, offsetCost P i j ≤ 64/P^4 := by
  unfold offsetCost; rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (quartic_row i) (by positivity : 0 ≤ 16/P^4)).trans_eq (by ring)

theorem same_block_lag {J b : ℕ} {P H t r : ℝ} (hP : 8 ≤ P) (i j : Fin J) (hne : i≠j)
    (hw : t-slotTime J P H b i ∈ Icc (0:ℝ) 4)
    (hr : r-(slotTime J P H b j+H) ∈ Icc (0:ℝ) 4) :
    1/(1+|(r-t)-H|)^4 ≤ offsetCost P i j := by
  dsimp only [slotTime] at hw hr
  rcases lt_or_gt_of_ne hne with hij|hji
  · have hn : 1 ≤ j.val-i.val := by change i.val < j.val at hij; omega
    have h : P*((j.val-i.val:ℕ):ℝ)-4 ≤ |r-t-H| := by
      rw [Nat.cast_sub hij.le]; linarith [le_abs_self (r-t-H),hw.2,hr.1]
    have he := separated_cycle_bound hP hn h
    simp only [offsetCost,if_neg hij.not_gt,if_pos hij]
    exact he.trans_eq (by ring)
  · have hn : 1 ≤ i.val-j.val := by change j.val < i.val at hji; omega
    have h : P*((i.val-j.val:ℕ):ℝ)-4 ≤ |r-t-H| := by
      rw [Nat.cast_sub hji.le]; linarith [neg_le_abs (r-t-H),hw.1,hr.2]
    exact (separated_cycle_bound hP hn h).trans_eq (by simp only [offsetCost,if_pos hji]; ring)

theorem cross_block_lag {R J : ℕ} {P H t r : ℝ} (hP : 4 < P) (hH : 0 < H)
    (b b' : Fin R) (i j : Fin J) (hb : b≠b')
    (hw : t-slotTime J P H b i ∈ Icc (0:ℝ) 4) (hr : r-(slotTime J P H b' j+H) ∈ Icc (0:ℝ) 4) :
    1/(1+|(r-t)-H|)^4 ≤ 1/H^4 := by
  have dp : 0 ≤ blockLength J P H := by unfold blockLength; positivity [show 0 ≤ P by linarith]
  have z (i : Fin J) : 0 ≤ (i.val:ℝ)*P := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have gap (b b' : Fin R) (hne : b<b') : (b.val:ℝ)*blockLength J P H+3*H+(J:ℝ)*P ≤ (b'.val:ℝ)*blockLength J P H := by
    have bn : (b.val:ℝ)+1 ≤ b'.val := by exact_mod_cast hne
    have he := mul_le_mul_of_nonneg_right bn dp
    rw [add_mul,one_mul] at he; exact (by simpa [blockLength,add_assoc] using he)
  have h : H ≤ 1+|r-t-H| := by
    dsimp only [slotTime] at hw hr
    rcases lt_or_gt_of_ne hb with hh|hh
    · linarith [le_abs_self (r-t-H),gap b b' hh,slot_end_le i hP,z j,hw.2,hr.1]
    · linarith [neg_le_abs (r-t-H),gap b' b hh,slot_end_le j hP,z i,hr.2,hw.1]
  exact one_div_le_one_div_of_le (pow_pos hH _) (pow_le_pow_left₀ hH.le h 4)

end PredictiveMemory.CubicExperiment.Calendar
