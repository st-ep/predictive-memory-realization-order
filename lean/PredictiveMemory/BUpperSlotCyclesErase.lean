import PredictiveMemory.BUpperSlotCyclesClock

/-! A complete erase on every scheduled use, and a uniform absolute bound
on all register values over startup and every later window. -/
noncomputable section
open Set Metric MeasureTheory Real
open scoped NNReal Topology
namespace PredictiveMemory.Cubic.Schedule.Grid
variable {B q D : ℕ} (G : Grid B)

def EraseStrip (K F : ℝ) (i : RegisterIndex q B D) (a b : ℝ) : Prop :=
  ∃ ρ : ℝ → ℝ, Continuous ρ ∧ (∫ s in a..b,ρ s)=1 ∧ ∀ t ∈ Icc a b,
    (G.gateSignal K i).value t=0 ∧ (G.decaySignal K F i).value t=F*ρ t

theorem coarse_erase (K F : ℝ) (j : Fin 3) (k : ℕ) (i : Fin (2*B^2)) (w : WordAddress q) :
    G.EraseStrip (D:=D) K F (.inl ((j,i),w)) (G.start j k+9*G.H/4) (G.start j k+11*G.H/4) := by
  refine ⟨G.idle j,(G.idle_regular j).continuous,G.idle_mass j k,fun t ht => ⟨?_,rfl⟩⟩
  change G.coarse j i t=0
  apply (G.coarse_timing j i).late k t
  · change G.start j k + _ + _ ≤ t
    linarith only [ht.1,(G.cellOffset i).2,G.H_pos]
  · change t ≤ G.start j (k+1)
    rw [G.next]; linarith only [ht.2,G.H_pos]

theorem permanent_erase (K F : ℝ) (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (sg : Bool) (m : Fin D) :
    G.EraseStrip (q:=q) K F (.inr (.inr ((j,g,sg),m))) (G.start j k+9*G.H/4) (G.start j k+11*G.H/4) := by
  refine ⟨G.idle j,(G.idle_regular j).continuous,G.idle_mass j k,fun t ht => ?_⟩
  have h : G.permanent j g t=0 := by
    apply (G.permanent_timing j g).late k t
    · change G.start j k+_+_ ≤ t; linarith only [ht.1,(G.groupOffset g).2,G.H_pos]
    · change t ≤ G.start j (k+1)
      rw [G.next]; linarith only [ht.2,G.H_pos]
  change K*G.permanent j g t=0 ∧ K*G.permanent j g t + F*G.idle j t=F*G.idle j t
  simp [h]

theorem detail_erase (K F : ℝ) (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (l : Fin B) (m : Fin D) (w : WordAddress q) :
    G.EraseStrip K F (.inr (.inl ((j,detail g l),m,w))) (G.groupStart j k g-6*G.r) (G.groupStart j k g-4*G.r) := by
  let S := G.detail_strips j k g l
  refine ⟨G.detailErase j _,(G.detailErase_regular j (detail g l)).continuous,S.erase_mass,fun t ht => ⟨?_,rfl⟩⟩
  have hframe : t ∈ Icc (G.groupStart j k g-6*G.r) (G.groupStart j k g+G.groupLength) :=
    ⟨ht.1,by linarith only [ht.2,G.r_pos,G.groupLength_pos]⟩
  simp only [gateSignal]; split_ifs
  · exact S.prestart_off t hframe (Or.inl (by linarith only [ht.2,(G.cell_times j k g l).1,G.r_pos]))
  · exact S.record_off t hframe (Or.inl (by linarith only [ht.2,(G.cell_times j k g l).1,G.r_pos]))

variable {K F R : ℝ}
  {mom : Clock q B D × State (registerCount q B D) → State D}
  {summary : Clock q B D × State (registerCount q B D) → State (registerCount q B D)}
  {u : Input 1} {z₀ : State (registerCount q B D)} {X : ℝ → State (registerCount q B D)}
  (hx : G.RecorderPath K F R mom summary u z₀ X)

include hx in
theorem erased_row {i : RegisterIndex q B D} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hs : G.EraseStrip K F i a b) :
    |X b (registerAddress i)| = exp (-F)*|X a (registerAddress i)| := by
  obtain ⟨ρ,hc,hmass,hg⟩ := hs
  apply WordPath.unit_erase (hx ⟨b,ha.trans hab⟩) _ ha hab le_rfl ρ hc hmass
  intro s hs
  rw [G.clockGate_time,G.clockDecay_time]; exact hg s hs

private theorem offset_idle (j : Fin 3) (k : ℕ) :
    G.start j k+9*G.H/4 = (G.origin j+9*G.H/4)+(3*G.H)*k ∧
    G.start j k+11*G.H/4 = (G.origin j+9*G.H/4)+(3*G.H)*k+G.H/2 := by
  dsimp [start,Upper.cycleStart]; constructor <;> ring

/-- Each row also has a fixed recurring complete erase starting at a
nonnegative time ≤8H, with period 3H. For detail choose its first
matching group in window 1, so the argument includes bank-zero startup. -/
theorem row_periodic_erase (K F : ℝ) (i : RegisterIndex q B D) :
    ∃ a d : ℝ, 0 ≤ a ∧ a ≤ 8*G.H ∧ 0 ≤ d ∧ d ≤ 3*G.H ∧
      ∀ k : ℕ, G.EraseStrip K F i (a+(3*G.H)*k) (a+(3*G.H)*k+d) := by
  have hbank (j : Fin 3) : 0 ≤ G.origin j ∧ G.origin j ≤ 2*G.H := by
    have hj : (j:ℝ) ≤ 2 := by exact_mod_cast (by omega : j.val ≤ 2)
    exact ⟨mul_nonneg (Nat.cast_nonneg _) G.H_pos.le,mul_le_mul_of_nonneg_right hj G.H_pos.le⟩
  rcases i with ⟨⟨j,i⟩,w⟩ | ⟨⟨j,d⟩,m,w⟩ | ⟨⟨j,g,sg⟩,m⟩
  · refine ⟨G.origin j+9*G.H/4,G.H/2,?_,?_,by linarith only [G.H_pos],by linarith only [G.H_pos],fun k => ?_⟩
    · exact add_nonneg (hbank j).1 (by linarith only [G.H_pos] : 0 ≤ 9*G.H/4)
    · linarith only [(hbank j).2,G.H_pos]
    · rw [←(G.offset_idle j k).2,←(G.offset_idle j k).1]
      convert G.coarse_erase (D:=D) K F j k i w using 1 <;> ring
  · obtain ⟨g,l,hg,rfl⟩ := G.detail_parts d
    let a := G.groupStart j 1 g-6*G.r
    have hgeom : G.groupStart j 1 g=G.origin j+3*G.H+(g:ℝ)*G.groupLength := by
      simp only [groupStart,start,Upper.cycleStart,Nat.cast_one,mul_one]
    have ha : 0 ≤ a := by dsimp [a]; rw [hgeom]; linarith only [(hbank j).1,(G.groupOffset g).1,G.H_pos,G.narrow,G.h_group,G.group_H]
    have hau : a ≤ 8*G.H := by dsimp [a]; rw [hgeom]; linarith only [(hbank j).2,(G.groupOffset g).2,G.groupLength_pos,G.r_pos,G.H_pos]
    refine ⟨a,2*G.r,ha,hau,by linarith only [G.r_pos],by linarith only [G.narrow,G.h_group,G.group_H,G.H_pos],fun k => ?_⟩
    have he : G.groupStart j (k+1) g=G.groupStart j 1 g+(3*G.H)*k := by
      dsimp [groupStart,start,Upper.cycleStart]; push_cast; ring
    convert G.detail_erase K F j (k+1) g l m w using 1 <;> rw [he] <;> dsimp [a] <;> ring
  · refine ⟨G.origin j+9*G.H/4,G.H/2,?_,?_,by linarith only [G.H_pos],by linarith only [G.H_pos],fun k => ?_⟩
    · exact add_nonneg (hbank j).1 (by linarith only [G.H_pos] : 0 ≤ 9*G.H/4)
    · linarith only [(hbank j).2,G.H_pos]
    · rw [←(G.offset_idle j k).2,←(G.offset_idle j k).1]
      convert G.permanent_erase (q:=q) K F j k g sg m using 1 <;> ring

def rawBudget (I C H : ℝ) := 2*(I+C*(8*H))+C*(3*H)

include hx in
theorem row_bound {S I : ℝ} (hR : 1 ≤ R) (hS : R ≤ S) (hK : 0 ≤ K) (hF : 1 ≤ F)
    (hm : ∀ t k, |mom (G.clockPhase K F t,clipRegister R (X t)) k| ≤ 1)
    (hs : ∀ t k, |summary (G.clockPhase K F t,clipRegister R (X t)) k| ≤ S)
    (hinit : ∀ i, |X 0 i| ≤ I) (i : RegisterIndex q B D) {t : ℝ} (ht : 0 ≤ t) :
    |X t (registerAddress i)| ≤ rawBudget I (G.forceCap q D K S) G.H := by
  obtain ⟨a,d,ha,ha',hd,hd',hstrip⟩ := G.row_periodic_erase K F i
  let C := G.forceCap q D K S
  have hS0 := (zero_le_one.trans hR).trans hS
  have hC : 0 ≤ C := by dsimp [C,forceCap];positivity
  have hp : 0 < 3*G.H := by linarith only [G.H_pos]
  apply (WordPath.periodic_bound (x:=fun s => X s (registerAddress i)) (C:=C) ha hp hd hd' hC (hinit _) hF
    (fun s t h₀ hst => G.row_move hx hR hS hK (zero_le_one.trans hF) hm hs i h₀ hst)
    (fun k => (G.erased_row hx (add_nonneg ha (mul_nonneg hp.le (Nat.cast_nonneg _)))
      (le_add_of_nonneg_right hd) (hstrip k)).le) _ ht).trans
  have h := mul_le_mul_of_nonneg_left (max_le ha' (by linarith only [G.H_pos] : 3*G.H ≤ 8*G.H)) hC
  dsimp [rawBudget]; change _ ≤ 2*(I+C*(8*G.H))+C*(3*G.H)
  linarith only [h]

end PredictiveMemory.Cubic.Schedule.Grid
