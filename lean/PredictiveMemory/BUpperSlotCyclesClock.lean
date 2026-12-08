import PredictiveMemory.BUpperSlotCyclesBounds
import PredictiveMemory.BUpperClockSchedule
import PredictiveMemory.BUpperScheduleStrips

/-! Quantitative register estimates after substituting the actual clock.
Whole-group speed for the word registers is independent of both gains and
of the taper width. -/
noncomputable section
open Set Metric MeasureTheory Real
open scoped NNReal Topology
namespace PredictiveMemory.Cubic.Schedule.Grid
variable {B q D : ℕ} (G : Grid B)

abbrev RecorderPath (K F R : ℝ)
    (mom : Clock q B D × State (registerCount q B D) → State D)
    (summary : Clock q B D × State (registerCount q B D) → State (registerCount q B D))
    (u : Input 1) (z₀ : State (registerCount q B D)) (X : ℝ → State (registerCount q B D)) :=
  ∀ T : ℝ≥0, WordPath (G.clockPhase K F) R (G.clockGate K F) (G.clockDecay K F) mom summary u z₀ T X

def dataSpeed (r R : ℝ) := max 1 (1/stripMass r)*R

def forceCap (q D : ℕ) (K S : ℝ) := (∑ i : RegisterIndex q B D, |(G.gateSignal K i).bounded.choose|)*S

theorem gate_cap (q D : ℕ) (K : ℝ) (i : RegisterIndex q B D) (t : ℝ) :
    |(G.gateSignal K i).value t| ≤ ∑ j : RegisterIndex q B D, |(G.gateSignal K j).bounded.choose| := by
  apply ((G.gateSignal K i).bounded.choose_spec t).trans (le_trans (le_abs_self _) _)
  exact Finset.single_le_sum (f:=fun j : RegisterIndex q B D => |(G.gateSignal K j).bounded.choose|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem decay_nonneg {K F : ℝ} (hK : 0 ≤ K) (hF : 0 ≤ F) (i : RegisterIndex q B D) (t : ℝ) :
    0 ≤ (G.decaySignal K F i).value t := by
  rcases i with ⟨⟨j,i⟩,w⟩ | ⟨⟨j,d⟩,k,w⟩ | ⟨⟨j,g,b⟩,k⟩
  · exact mul_nonneg hF (G.idle_nonneg j t)
  · exact mul_nonneg hF (G.detailErase_nonneg j d t)
  · exact add_nonneg (mul_nonneg hK (G.permanent_bounds j g t).1) (mul_nonneg hF (G.idle_nonneg j t))

variable {K F R : ℝ}
  {mom : Clock q B D × State (registerCount q B D) → State D}
  {summary : Clock q B D × State (registerCount q B D) → State (registerCount q B D)}
  {u : Input 1} {z₀ : State (registerCount q B D)} {X : ℝ → State (registerCount q B D)}
  (hx : G.RecorderPath K F R mom summary u z₀ X)

private theorem source_cap {S : ℝ} (hR : 1 ≤ R) (hS : R ≤ S) (i : RegisterIndex q B D)
    (t : ℝ) (hm : ∀ k, |mom (G.clockPhase K F t,clipRegister R (X t)) k| ≤ 1)
    (hs : ∀ k, |summary (G.clockPhase K F t,clipRegister R (X t)) k| ≤ S) :
    |(registerSource i).eval (clipRegister R (X t)) (mom (G.clockPhase K F t,clipRegister R (X t)))
      (summary (G.clockPhase K F t,clipRegister R (X t)))| ≤ S := by
  by_cases h : ∃ k, registerSource i=RegisterSource.transfer k
  · obtain ⟨k,hk⟩ := h; simpa [hk,RegisterSource.eval] using hs k
  · exact (WordPath.data_source_bound hR i (fun k hk => h ⟨k,hk⟩) t hm).trans hS

include hx in
theorem row_move {S : ℝ} (hR : 1 ≤ R) (hS : R ≤ S) (hK : 0 ≤ K) (hF : 0 ≤ F)
    (hm : ∀ t k, |mom (G.clockPhase K F t,clipRegister R (X t)) k| ≤ 1)
    (hs : ∀ t k, |summary (G.clockPhase K F t,clipRegister R (X t)) k| ≤ S)
    (i : RegisterIndex q B D) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |X b (registerAddress i)| ≤ |X a (registerAddress i)|+G.forceCap q D K S*(b-a) := by
  have hs0 := (zero_le_one.trans hR).trans hS
  apply WordPath.row_growth (hx ⟨b,ha.trans hab⟩) (registerAddress i) ha hab le_rfl (by unfold forceCap; positivity)
  intro s _
  rw [G.clockDecay_time]
  refine ⟨?_,G.decay_nonneg hK hF i s⟩
  simp only [wordForcing,Equiv.symm_apply_apply,G.clockGate_time,abs_mul]
  apply mul_le_mul _ (G.source_cap hR hS i s (hm s) (hs s)) (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hn := signedLetter_bounds (registerLetter i) ((inputRep u).val s)
  rw [abs_of_nonneg hn.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hn.2).trans (G.gate_cap q D K i s)

theorem start_nonneg (j : Fin 3) (k : ℕ) : 0 ≤ G.start j k := by
  dsimp [start,origin,Upper.cycleStart]; positivity [G.H_pos]

theorem group_times (j : Fin 3) (k : ℕ) (g : Fin (2*B)) :
    G.start j k ≤ G.groupStart j k g ∧ G.groupStart j k g+G.groupLength ≤ G.start j k+2*G.H := by
  dsimp [groupStart]; constructor <;> linarith only [(G.groupOffset g).1,(G.groupOffset g).2]

theorem cell_times (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (l : Fin B) :
    G.groupStart j k g ≤ G.cellStart j k g l ∧ G.cellStart j k g l+G.h ≤ G.groupStart j k g+G.groupLength := by
  dsimp [cellStart]; constructor <;> linarith only [(G.cellInGroup l).1,(G.cellInGroup l).2]

theorem idle_active (j : Fin 3) (k : ℕ) {t : ℝ} (ht : t ∈ Icc (G.start j k) (G.start j k+2*G.H)) :
    G.idle j t=0 := by
  apply G.idle_off j k ⟨ht.1,by rw [G.next];linarith only [ht.2,G.H_pos]⟩
  exact Or.inl (by linarith only [ht.2,G.H_pos])

include hx in
theorem group_coarse_speed (hR : 1 ≤ R)
    (hm : ∀ t k, |mom (G.clockPhase K F t,clipRegister R (X t)) k| ≤ 1)
    (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (i : Fin (2*B^2)) (w : WordAddress q)
    {a b : ℝ} (ha : G.groupStart j k g ≤ a) (hab : a ≤ b) (hb : b ≤ G.groupStart j k g+G.groupLength) :
    |clipRegister R (X b) (coarseAddress (j,i) w)-clipRegister R (X a) (coarseAddress (j,i) w)| ≤
      dataSpeed G.r R*(b-a) := by
  have gt := G.group_times j k g
  have h0 := (G.start_nonneg j k).trans (gt.1.trans ha)
  apply WordPath.clipped_data_speed (hx ⟨b,h0.trans hab⟩) hR (.inl ((j,i),w)) WordPath.coarse_source h0 hab le_rfl (fun t _ => hm t)
  intro t ht
  rw [G.clockGate_time,G.clockDecay_time]
  change |G.coarse j i t| ≤ _ ∧ F*G.idle j t=0
  rw [G.idle_active j k ⟨(gt.1.trans ha).trans ht.1,(ht.2.trans hb).trans gt.2⟩,mul_zero,abs_of_nonneg (G.coarse_bounds j i t).1]
  exact ⟨(G.coarse_bounds j i t).2.trans (le_max_left ..),rfl⟩

include hx in
theorem group_detail_speed (hR : 1 ≤ R)
    (hm : ∀ t k, |mom (G.clockPhase K F t,clipRegister R (X t)) k| ≤ 1)
    (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (l : Fin B) (m : Fin D) (w : WordAddress q)
    {a b : ℝ} (ha : G.groupStart j k g ≤ a) (hab : a ≤ b) (hb : b ≤ G.groupStart j k g+G.groupLength) :
    |clipRegister R (X b) (detailAddress (j,detail g l) m w)-
      clipRegister R (X a) (detailAddress (j,detail g l) m w)| ≤ dataSpeed G.r R*(b-a) := by
  have gt := G.group_times j k g
  have h0 := (G.start_nonneg j k).trans (gt.1.trans ha)
  apply WordPath.clipped_data_speed (hx ⟨b,h0.trans hab⟩) hR (.inr (.inl ((j,detail g l),m,w))) WordPath.detail_source h0 hab le_rfl (fun t _ => hm t)
  intro t ht
  have hframe : t ∈ Icc (G.groupStart j k g-6*G.r) (G.groupStart j k g+G.groupLength) :=
    ⟨by linarith only [ha,ht.1,G.r_pos],ht.2.trans hb⟩
  have hstrip := G.detail_strips j k g l
  rw [G.clockGate_time,G.clockDecay_time]
  refine ⟨?_,?_⟩
  · simp only [gateSignal]; split_ifs
    · change |G.prestart j (detail g l) t| ≤ _
      rw [abs_of_nonneg (G.prestart_nonneg j _ t),G.prestart_on_group j k g l hframe]
      exact (div_le_div_of_nonneg_right (Upper.gateTrain_bounds ..).2 (stripMass_pos G.r_pos).le).trans (le_max_right ..)
    · change |G.record j (detail g l) t| ≤ _
      rw [abs_of_nonneg (G.record_nonneg j _ t)]
      exact (hstrip.record_bounds t hframe).2.trans (le_max_left ..)
  · change F*G.detailErase j (detail g l) t=0
    rw [hstrip.erase_off t hframe (Or.inr (by linarith only [ha,ht.1,G.r_pos])),mul_zero]

end PredictiveMemory.Cubic.Schedule.Grid
