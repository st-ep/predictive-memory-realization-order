import PredictiveMemory.BUpperSlotCyclesErase

/-! Initial values at each use of an actual addressed register. The
startup empty detailed word is initialized to its first chord moment. -/
noncomputable section
open Set Metric MeasureTheory Real
open scoped NNReal Topology
namespace PredictiveMemory.Cubic.Schedule.Grid
variable {B q D : ℕ} (G : Grid B)

def initialRow (v : State D) : RegisterIndex q B D → ℝ
  | .inr (.inl ((j,d),m,w)) => if j.val=0 ∧ d.val=0 ∧ w.val=0 then v m else 0
  | _ => 0

def initialRegisters (v : State D) : State (registerCount q B D) := fun i => initialRow v (registerAddress.symm i)

theorem initialRegisters_at (v : State D) (i : RegisterIndex q B D) :
    initialRegisters v (registerAddress i)=initialRow v i := by simp [initialRegisters]

theorem initialRegisters_bounded (v : State D) (hv : ∀ k, |v k| ≤ 1) (i : Fin (registerCount q B D)) :
    |initialRegisters v i| ≤ 1 := by
  obtain ⟨i,rfl⟩ := registerAddress.surjective i
  rw [initialRegisters_at]; rcases i with ⟨_,_⟩ | ⟨⟨j,d⟩,m,w⟩ | ⟨_,_⟩
  · norm_num [initialRow]
  · simp only [initialRow]; split_ifs <;> simp [hv]
  · norm_num [initialRow]

variable {K F R : ℝ}
  {mom : Clock q B D × State (registerCount q B D) → State D}
  {summary : Clock q B D × State (registerCount q B D) → State (registerCount q B D)}
  {u : Input 1} {v : State D} {X : ℝ → State (registerCount q B D)}
  (hx : G.RecorderPath K F R mom summary u (initialRegisters v) X)

include hx in
theorem initial_value (i : RegisterIndex q B D) : X 0 (registerAddress i)=initialRow v i := by
  have H := (hx 0).eqn 0 (by simp)
  simp only [intervalIntegral.integral_same,add_zero] at H
  rw [H,initialRegisters_at]

include hx in
theorem off_growth (hK : 0 ≤ K) (hF : 0 ≤ F) (i : RegisterIndex q B D) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hg : ∀ t ∈ Icc a b, (G.gateSignal K i).value t=0) :
    |X b (registerAddress i)| ≤ |X a (registerAddress i)| := by
  have h := WordPath.row_growth (hx ⟨b,ha.trans hab⟩) (registerAddress i) ha hab le_rfl (C:=0) le_rfl (by
    intro t ht
    rw [G.clockDecay_time]
    refine ⟨?_,G.decay_nonneg hK hF i t⟩
    simp only [wordForcing,G.clockGate_time,hg t ht,zero_mul,abs_zero,le_refl])
  simpa using h

theorem record_before_first {o d t : ℝ} (j : Fin 3) (ht : t ≤ G.origin j+o) :
    Upper.recordGate G.H o d G.w (G.origin j) t=0 := by
  apply Upper.gateTrain_zero G.w_pos
  intro k; apply le_trans _ (neg_le_abs _)
  linarith only [ht,mul_nonneg (by linarith only [G.H_pos] : 0 ≤ 3*G.H) (Nat.cast_nonneg (α:=ℝ) k)]

include hx in
private theorem bank_entry {e o d A : ℝ} (he : 0 ≤ e) (hK : 0 ≤ K) (hF : 0 ≤ F)
    (j : Fin 3) (i : RegisterIndex q B D) (hi : initialRow v i=0)
    (ho : 0 ≤ o) (hd : 0 < d) (hfit : o+d ≤ 2*G.H)
    (hg : ∀ t,(G.gateSignal K i).value t=A*Upper.recordGate G.H o d G.w (G.origin j) t)
    (herase : ∀ k, G.EraseStrip K F i (G.start j k+9*G.H/4) (G.start j k+11*G.H/4))
    (hres : ∀ t, 0 ≤ t → exp (-F)*|X t (registerAddress i)| ≤ e) (k : ℕ) :
    |X (G.start j k+o) (registerAddress i)| ≤ e := by
  have timing := Upper.concrete_timing G.H_pos ho hd hfit G.w_pos (le_refl (0:ℝ)) (G.origin j)
  cases k with
  | zero =>
    have h := G.off_growth hx hK hF i (a:=0) le_rfl (add_nonneg (G.start_nonneg j 0) ho) (fun t ht => by
      rw [hg,G.record_before_first j (by simpa [start,Upper.cycleStart] using ht.2),mul_zero])
    simpa [G.initial_value hx i,hi] using h.trans (by rw [G.initial_value hx i,hi,abs_zero];exact he)
  | succ k =>
    let a := G.start j k+9*G.H/4
    let b := G.start j k+11*G.H/4
    have ha : 0 ≤ a := by dsimp [a];linarith only [G.start_nonneg j k,G.H_pos]
    have hab : a ≤ b := by dsimp [a,b];linarith only [G.H_pos]
    have hb : b ≤ G.start j (k+1) := by dsimp [b];rw [G.next];linarith only [G.H_pos]
    have er := (G.erased_row hx ha hab (herase k)).le.trans (hres a ha)
    apply le_trans _ er
    apply G.off_growth hx hK hF i (ha.trans hab) (hb.trans (le_add_of_nonneg_right ho))
    intro t ht
    rw [hg]; apply mul_eq_zero_of_right
    by_cases h : t ≤ G.start j (k+1)
    · apply timing.late k t _ h
      dsimp [b] at ht; change G.start j k+o+d ≤ t; linarith only [ht.1,hfit,G.H_pos]
    · exact timing.early (k+1) t (le_of_not_ge h) ht.2

include hx in
theorem coarse_entry {e : ℝ} (he : 0 ≤ e) (hK : 0 ≤ K) (hF : 0 ≤ F)
    (hres : ∀ i t, 0 ≤ t → exp (-F)*|X t i| ≤ e) (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (l : Fin B) (w : WordAddress q) :
    |X (G.cellStart j k g l) (coarseAddress (j,cell g l) w)| ≤ e := by
  rw [G.relativeCell]
  apply G.bank_entry hx he hK hF j (.inl ((j,cell g l),w)) rfl (G.cellOffset _).1 G.h_pos (G.cellOffset _).2 (A:=1)
    (fun t => by simp [gateSignal,coarse]) (fun k => G.coarse_erase K F j k _ w) (hres _)

include hx in
theorem permanent_entry {e : ℝ} (he : 0 ≤ e) (hK : 0 ≤ K) (hF : 0 ≤ F)
    (hres : ∀ i t, 0 ≤ t → exp (-F)*|X t i| ≤ e) (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (sg : Bool) (m : Fin D) :
    |X (G.groupStart j k g) (registerAddress (.inr (.inr ((j,g,sg),m))))| ≤ e :=
  G.bank_entry hx he hK hF j (.inr (.inr ((j,g,sg),m))) rfl (G.groupOffset g).1 G.groupLength_pos (G.groupOffset g).2
    (fun _ => rfl) (fun k => G.permanent_erase K F j k g sg m) (hres _) k

theorem first_group (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (hz : G.groupStart j k g < 6*G.r) :
    j.val=0 ∧ k=0 ∧ g.val=0 ∧ G.groupStart j k g=0 := by
  have h : (j:ℝ)*G.H+3*G.H*k+(g:ℝ)*G.groupLength < 6*G.r := hz
  have hj0 : 0 ≤ (j:ℝ)*G.H := mul_nonneg (Nat.cast_nonneg _) G.H_pos.le
  have hk0 : 0 ≤ 3*G.H*k := mul_nonneg (by linarith only [G.H_pos]) (Nat.cast_nonneg k)
  have hg0 := (G.groupOffset g).1
  have hj : j.val=0 := by
    by_contra ne
    have h1 : (1:ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j.val)
    linarith only [le_mul_of_one_le_left G.H_pos.le h1,hk0,hg0,h,G.narrow,G.h_group,G.group_H,G.r_pos]
  have hk : k=0 := by
    by_contra ne
    have h1 : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    linarith only [le_mul_of_one_le_right (by linarith only [G.H_pos] : 0 ≤ 3*G.H) h1,hj0,hg0,h,G.narrow,G.h_group,G.group_H,G.r_pos]
  have hg : g.val=0 := by
    by_contra ne
    have h1 : (1:ℝ) ≤ g := by exact_mod_cast (by omega : 1 ≤ g.val)
    linarith only [le_mul_of_one_le_left G.groupLength_pos.le h1,hj0,hk0,h,G.narrow,G.h_group,G.r_pos]
  exact ⟨hj,hk,hg,by simp [groupStart,start,origin,Upper.cycleStart,hj,hk,hg]⟩

end PredictiveMemory.Cubic.Schedule.Grid
