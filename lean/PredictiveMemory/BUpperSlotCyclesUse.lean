import PredictiveMemory.BUpperSlotCyclesEntry

/-! Every reused detail slot is ready before its sampler or word gate
opens. Coarse data and signed permanent summaries remain fixed through
the remainder of their window. -/
noncomputable section
open Set Metric MeasureTheory Real
open scoped NNReal Topology
namespace PredictiveMemory.Cubic.Schedule.Grid
variable {B q D : ℕ} (G : Grid B)
variable {K F R : ℝ}
  {mom : Clock q B D × State (registerCount q B D) → State D}
  {summary : Clock q B D × State (registerCount q B D) → State (registerCount q B D)}
  {u : Input 1} {v : State D} {X : ℝ → State (registerCount q B D)}
  (hx : G.RecorderPath K F R mom summary u (initialRegisters v) X)

include hx in
theorem held_row {i : RegisterIndex q B D} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hgate : ∀ t ∈ Icc a b, (G.gateSignal K i).value t=0 ∧ (G.decaySignal K F i).value t=0) :
    X b (registerAddress i)=X a (registerAddress i) := by
  apply WordPath.held (hx ⟨b,ha.trans hab⟩) _ ha hab le_rfl
  intro t ht; rw [G.clockGate_time,G.clockDecay_time];exact hgate t ht

include hx in
private theorem detail_entry_aux {e : ℝ} (he : 0 ≤ e) (hK : 0 ≤ K) (hF : 0 ≤ F)
    (hres : ∀ i t, 0 ≤ t → exp (-F)*|X t i| ≤ e) (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (l : Fin B)
    (m : Fin D) (w : WordAddress q) {t : ℝ} (ht₀ : 0 ≤ t) (hz : G.groupStart j k g-4*G.r ≤ t)
    (hearly : t ≤ G.cellStart j k g l) (hpre : w.val=0 → t ≤ G.cellStart j k g l-2*G.r)
    (hfirst : G.groupStart j k g < 6*G.r → initialRow v (.inr (.inl ((j,detail g l),m,w)))=0) :
    |X t (detailAddress (j,detail g l) m w)| ≤ e := by
  let i : RegisterIndex q B D := .inr (.inl ((j,detail g l),m,w))
  let z := G.groupStart j k g
  have ct := G.cell_times j k g l
  have S := G.detail_strips j k g l
  have off s (hl : z-6*G.r ≤ s) (hu : s ≤ t) : (G.gateSignal K i).value s=0 := by
    have hs : s ∈ Icc (G.groupStart j k g-6*G.r) (G.groupStart j k g+G.groupLength) := ⟨hl,by linarith only [hu,hearly,ct.2,G.h_pos]⟩
    simp only [i,gateSignal]; split_ifs with hw
    · exact S.prestart_off s hs (Or.inl (hu.trans (hpre hw)))
    · exact S.record_off s hs (Or.inl (hu.trans hearly))
  by_cases h : 0 ≤ z-6*G.r
  · have hab : z-6*G.r ≤ z-4*G.r := by linarith only [G.r_pos]
    have hreset := G.erased_row hx h hab (G.detail_erase K F j k g l m w)
    exact (G.off_growth hx hK hF i (h.trans hab) hz (fun s hs => off s (hab.trans hs.1) hs.2)).trans
      (hreset.le.trans (hres _ _ h))
  · have hlt : G.groupStart j k g < 6*G.r := by dsimp [z] at h;linarith
    have hg := G.off_growth hx hK hF i (a:=0) le_rfl ht₀ (fun s hs => off s ((le_of_not_ge h).trans hs.1) hs.2)
    rw [G.initial_value hx i,show initialRow v i=0 from hfirst hlt,abs_zero] at hg
    exact hg.trans he

include hx in
theorem detail_word_entry {e : ℝ} (he : 0 ≤ e) (hK : 0 ≤ K) (hF : 0 ≤ F)
    (hres : ∀ i t, 0 ≤ t → exp (-F)*|X t i| ≤ e) (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (l : Fin B)
    (m : Fin D) (w : WordAddress q) (hw : w.val≠0) :
    |X (G.cellStart j k g l) (detailAddress (j,detail g l) m w)| ≤ e := by
  have ct := (G.cell_times j k g l).1
  apply G.detail_entry_aux hx he hK hF hres j k g l m w
    (((G.start_nonneg j k).trans (G.group_times j k g).1).trans ct) (by linarith only [ct,G.r_pos]) le_rfl
    (fun h => False.elim (hw h)) (fun _ => by simp [initialRow,hw])

theorem sample_nonnegative (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (l : Fin B)
    (ha : 0 < G.cellStart j k g l) : 0 ≤ G.cellStart j k g l-2*G.r := by
  by_cases h : G.groupStart j k g < 6*G.r
  · have h0 := (G.first_group j k g h).2.2.2
    rw [cellStart,h0,zero_add] at ha ⊢
    have hl : (1:ℝ) ≤ l := by
      have hl : (0:ℝ) < l := pos_of_mul_pos_left ha G.h_pos.le
      exact_mod_cast (Nat.succ_le_of_lt (Nat.cast_pos.mp hl))
    linarith only [le_mul_of_one_le_left G.h_pos.le hl,G.narrow,G.r_pos]
  · linarith only [(le_of_not_gt h),(G.cell_times j k g l).1,G.r_pos]

include hx in
theorem detail_sample_entry {e : ℝ} (he : 0 ≤ e) (hK : 0 ≤ K) (hF : 0 ≤ F)
    (hres : ∀ i t, 0 ≤ t → exp (-F)*|X t i| ≤ e) (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (l : Fin B)
    (m : Fin D) (hc : 0 < G.cellStart j k g l) :
    |X (G.cellStart j k g l-2*G.r) (prestartAddress (j,detail g l) m)| ≤ e := by
  have ct := (G.cell_times j k g l).1
  apply G.detail_entry_aux hx he hK hF hres j k g l m _ (G.sample_nonnegative j k g l hc)
    (by linarith only [ct,G.r_pos]) (by linarith only [G.r_pos]) (fun _ => le_rfl)
  intro hz
  have h := G.first_group j k g hz
  have hd : (detail g l).val≠0 := by
    intro hzero
    have hl : l.val=0 := by simpa [detail,h.2.2.1] using hzero
    simpa [cellStart,h.2.2.2,hl] using hc
  simp [initialRow,hd]

include hx in
theorem coarse_frozen (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (l : Fin B) (w : WordAddress q)
    {t : ℝ} (ht : G.cellStart j k g l+G.h ≤ t) (he : t ≤ G.start j k+2*G.H) :
    X t (coarseAddress (j,cell g l) w)=X (G.cellStart j k g l+G.h) (coarseAddress (j,cell g l) w) := by
  have ha := (G.group_times j k g).1.trans (G.cell_times j k g l).1
  apply G.held_row hx (i:=.inl ((j,cell g l),w)) (by linarith only [G.start_nonneg j k,ha,G.h_pos]) ht
  intro s hs
  change G.coarse j (cell g l) s=0 ∧ F*G.idle j s=0
  rw [G.idle_active j k ⟨by linarith only [hs.1,ha,G.h_pos],hs.2.trans he⟩,mul_zero]
  refine ⟨(G.coarse_timing j _).late k s ?_ ?_,rfl⟩
  · rw [G.relativeCell] at hs;exact hs.1
  · change s ≤ G.start j (k+1);rw [G.next];linarith only [hs.2,he,G.H_pos]

include hx in
theorem detail_frozen (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (l : Fin B) (m : Fin D) (w : WordAddress q)
    {a t : ℝ} (hstart : G.cellStart j k g l ≤ a) (hword : w.val≠0 → G.cellStart j k g l+G.h ≤ a)
    (hat : a ≤ t) (hend : t ≤ G.groupStart j k g+G.groupLength) :
    X t (detailAddress (j,detail g l) m w)=X a (detailAddress (j,detail g l) m w) := by
  have hh := (G.cell_times j k g l).1.trans hstart
  have ha := ((G.start_nonneg j k).trans (G.group_times j k g).1).trans hh
  apply G.held_row hx (i:=.inr (.inl ((j,detail g l),m,w))) ha hat
  intro s hs
  have S := G.detail_strips j k g l
  have hframe : s ∈ Icc (G.groupStart j k g-6*G.r) (G.groupStart j k g+G.groupLength) :=
    ⟨by linarith only [hs.1,hh,G.r_pos],hs.2.trans hend⟩
  refine ⟨?_,?_⟩
  · simp only [gateSignal]; split_ifs with h
    · exact S.prestart_off s hframe (Or.inr (hstart.trans hs.1))
    · exact S.record_off s hframe (Or.inr ((hword h).trans hs.1))
  · change F*G.detailErase j (detail g l) s=0
    rw [S.erase_off s hframe (Or.inr (by linarith only [hh,hs.1,G.r_pos])),mul_zero]

include hx in
theorem permanent_frozen (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (sg : Bool) (m : Fin D)
    {t : ℝ} (ht : G.groupStart j k g+G.groupLength ≤ t) (he : t ≤ G.start j k+2*G.H) :
    let i := registerAddress (q:=q) (.inr (.inr ((j,g,sg),m)))
    X t i=X (G.groupStart j k g+G.groupLength) i := by
  have hg := G.group_times j k g
  apply G.held_row hx (i:=.inr (.inr ((j,g,sg),m))) (by linarith only [G.start_nonneg j k,hg.1,G.groupLength_pos]) ht
  intro s hs
  have hr := (G.permanent_timing j g).late k s hs.1 (show s ≤ G.start j (k+1) by rw [G.next];linarith only [hs.2,he,G.H_pos])
  have hd := G.idle_active j k ⟨by linarith only [hs.1,hg.1,G.groupLength_pos],hs.2.trans he⟩
  change K*G.permanent j g s=0 ∧ K*G.permanent j g s+F*G.idle j s=0
  simp [hr,hd]

end PredictiveMemory.Cubic.Schedule.Grid
