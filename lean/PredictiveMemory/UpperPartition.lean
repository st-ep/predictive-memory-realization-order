import PredictiveMemory.UpperWindow
import PredictiveMemory.UpperParameters

noncomputable section
open Set Real
open scoped NNReal
namespace PredictiveMemory.Upper
variable {n m d M : ℕ} {δ η H : ℝ}

def cellTimes (t : ℝ≥0) (b δ : ℝ≥0) (i : ℕ) := min t (b + i*δ)

theorem BlockScheme.active_window (S : BlockScheme n m d δ η) (P : Ensemble n m)
    (u : Input m) (t : ℝ≥0) {b : ℝ} (hb : 0 ≤ b) (hbt : b ≤ t)
    (ht : (t:ℝ) ≤ b+2*H) (hstart : b=0 ∨ H/2 ≤ (t:ℝ)-b)
    (hδ : 0<δ) (hη : 0≤η) (hM : (M:ℝ)*δ=2*H)
    (q : Fin M → State d) {τ e : ℝ}
    (hmod : ∀ v w : Fin M → State d, (∀ i, ‖v i‖ ≤ ‖S.I‖*exp (S.K*δ)) →
      (∀ i, dist (v i) (w i) ≤ τ) → |S.readWindow P v - S.readWindow P w| < e)
    (hslot : ∀ i : Fin M, let a := b+(i:ℝ)*δ
      dist (q i) (S.ideal (shiftInput u a) (max a (min (t:ℝ) (a+δ))-a)) ≤ τ) :
    |S.readWindow P q - output P u t| ≤ e + 160*sqrt n*(exp (-H/4)+(M:ℝ)*η) := by
  let times := cellTimes t ⟨b,hb⟩ ⟨δ,hδ.le⟩
  have htimes (i : ℕ) : (times i:ℝ) = min (t:ℝ) (b+(i:ℝ)*δ) := by simp [times,cellTimes]
  have hzero : (times 0:ℝ)=b := by rw [htimes]; simp [min_eq_right hbt]
  have hend : times M = t := by apply NNReal.eq; rw [htimes,hM,min_eq_left ht]
  have hmono : Monotone times := by
    intro i j hij
    change (times i:ℝ) ≤ (times j:ℝ)
    rw [htimes,htimes]; gcongr
  have hlen (i : ℕ) : ((times (i+1)-times i : ℝ≥0):ℝ) ≤ δ := by
    rw [NNReal.coe_sub (hmono (Nat.le_succ i)),htimes,htimes]
    push_cast
    rcases le_total (t:ℝ) (b+i*δ) with he|he
    · rw [min_eq_left he,min_eq_left (by nlinarith : (t:ℝ) ≤ b+(i+1)*δ)]; linarith
    · rw [min_eq_right he]; linarith [min_le_right (t:ℝ) (b+(i+1)*δ)]
  let v (i : Fin M) := S.ideal (shiftInput u (times i.val))
    (times (i.val+1)-times i.val : ℝ≥0)
  have hst : times 0=0 ∨ H/2 ≤ (times M:ℝ)-(times 0:ℝ) := by
    rw [hend,hzero]; exact hstart.imp (fun hz => NNReal.eq (hzero.trans hz)) id
  have hphys := S.window_output_error P u times v hη hmono (fun i _ => hlen i) (fun _ => rfl) hst
  rw [hend] at hphys
  have hrec : ∀ i, dist (v i) (q i) ≤ τ := by
    intro i
    rw [dist_comm]
    specialize hslot i
    dsimp only at hslot
    dsimp only [v]
    rw [NNReal.coe_sub (hmono (Nat.le_succ _)),htimes,htimes]
    push_cast
    let a := b+(i:ℝ)*δ
    have hae : a ≤ a+δ := by linarith
    have heq : b+((i:ℝ)+1)*δ=a+δ := by dsimp [a]; ring
    rw [heq]
    change dist _ (S.ideal (shiftInput u (min (t:ℝ) a)) (min (t:ℝ) (a+δ)-min (t:ℝ) a)) ≤ τ
    change dist _ (S.ideal (shiftInput u a) (max a (min (t:ℝ) (a+δ))-a)) ≤ τ at hslot
    rcases le_total (t:ℝ) a with he|he
    · rw [min_eq_left he,min_eq_left (he.trans hae),sub_self,S.initial]
      simpa [min_eq_left (he.trans hae),max_eq_left he,S.initial] using hslot
    · simpa only [min_eq_right he,max_eq_right (le_min he hae)] using hslot
  have hnorm (i : Fin M) : ‖v i‖ ≤ ‖S.I‖*exp (S.K*δ) := by
    let a : ℝ := times i.val
    let z := times (i.val+1) - times i.val
    have ht' : a ≤ a+(z:ℝ) := le_add_of_nonneg_right z.2
    have hc := shifted_onCell (fun x c => S.A c x) u ht' (S.solves (shiftInput u a))
    have hh := hc.norm_bound ht' S.K.2 (fun s _ => ((S.A _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (S.bound _) (norm_nonneg _))) (t:=a+(z:ℝ)) ⟨ht',le_rfl⟩
    simp only [add_sub_cancel_left,sub_self,S.initial] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (hlen i.val) S.K.2)) (norm_nonneg _))
  have hnear := hmod v q hnorm hrec
  rw [abs_sub_comm] at hnear
  exact (abs_sub_le _ (S.readWindow P v) _).trans (add_le_add hnear.le hphys)

end PredictiveMemory.Upper
