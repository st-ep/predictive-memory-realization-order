import PredictiveMemory.BUpperSlotCyclesRecords

/-! The stored zeroth detailed word is the normalized prestart chord
average, except at the first startup cell, where it is initialized from
the prescribed rest message. -/
noncomputable section
open Set Metric MeasureTheory Real
open scoped NNReal Topology
namespace PredictiveMemory.Cubic.Schedule.Grid
variable {B q D N : ℕ} (G : Grid B)

def cellEntryAtoms (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (l : Fin B)
    (p : ℝ → State N) (π₀ : State N) : State N :=
  let a := G.cellStart j k g l
  if a=0 then π₀ else averageAtoms (G.prestart j (detail g l)) p (a-2*G.r) a

theorem entry_probability (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (l : Fin B)
    (p : ℝ → State N) (hp : Continuous p) (hn : ∀ t i, 0 ≤ p t i) (hs : ∀ t, ∑ i,p t i=1)
    (π₀ : State N) (hπ : (∀ i,0 ≤ π₀ i) ∧ ∑ i,π₀ i=1) :
    (∀ i,0 ≤ G.cellEntryAtoms j k g l p π₀ i) ∧ ∑ i,G.cellEntryAtoms j k g l p π₀ i=1 := by
  unfold cellEntryAtoms;split_ifs
  · exact hπ
  · exact averageAtoms_probability (by linarith only [G.r_pos]) _ p
      (G.prestart_regular j (detail g l)).continuous.continuousOn hp.continuousOn
      (fun t _ => G.prestart_nonneg j _ t) (G.detail_strips j k g l).prestart_mass (fun t _ => hn t) (fun t _ => hs t)

theorem moment_probability_bound (φ : Fin D → Fin N → ℝ) (hφ : ∀ k i, |φ k i| ≤ 1)
    (p : State N) (hn : ∀ i,0 ≤ p i) (hs : ∑ i,p i=1) (k : Fin D) :
    |momentTable φ p k| ≤ 1 := by
  rw [momentTable_apply]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply le_trans _ hs.le
  apply Finset.sum_le_sum;intro i _
  rw [abs_mul,abs_of_nonneg (hn i)]
  exact mul_le_of_le_one_left (hn i) (hφ k i)

private theorem at_zero (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (l : Fin B) (ha : G.cellStart j k g l=0) :
    j.val=0 ∧ (detail g l).val=0 := by
  have ct := G.cell_times j k g l
  have h0 := (G.start_nonneg j k).trans (G.group_times j k g).1
  have h := G.first_group j k g (by linarith only [ct.1,ha,G.r_pos])
  have hl : l.val=0 := by
    have hval : (l:ℝ)*G.h=0 := by simpa [cellStart,h.2.2.2] using ha
    exact_mod_cast ((mul_eq_zero.mp hval).resolve_right G.h_pos.ne')
  exact ⟨h.1,by simp [detail,h.2.2.1,hl]⟩

theorem sample_recorded {K F R e : ℝ}
    {mom : Clock q B D × State (registerCount q B D) → State D}
    {summary : Clock q B D × State (registerCount q B D) → State (registerCount q B D)}
    {u : Input 1} {X : ℝ → State (registerCount q B D)}
    (φ : Fin D → Fin N → ℝ) (hφ : ∀ k i, |φ k i| ≤ 1)
    (p : ℝ → State N) (hp : Continuous p) (hn : ∀ t i, 0 ≤ p t i) (hs : ∀ t, ∑ i,p t i=1)
    (π₀ : State N) (hπ : (∀ i,0 ≤ π₀ i) ∧ ∑ i,π₀ i=1)
    (hx : G.RecorderPath K F R mom summary u (initialRegisters (momentTable φ π₀)) X)
    (hR : 1 ≤ R) (hK : 0 ≤ K) (hF : 0 ≤ F) (he : 0 ≤ e) (hres : ∀ i t, 0 ≤ t → exp (-F)*|X t i| ≤ e)
    (source : ∀ t, 0 ≤ t → ∀ k, mom (G.clockPhase K F t,clipRegister R (X t)) k=momentTable φ (p t) k)
    (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (l : Fin B) {t : ℝ}
    (ht : G.cellStart j k g l ≤ t) (hend : t ≤ G.groupStart j k g+G.groupLength) :
    dist ((groupArguments j g (G.runningArguments R X j t) l).2.2.1)
      (momentTable φ (G.cellEntryAtoms j k g l p π₀)) ≤ e := by
  let a := G.cellStart j k g l
  let d := detail g l
  have ha : 0 ≤ a := ((G.start_nonneg j k).trans (G.group_times j k g).1).trans (G.cell_times j k g l).1
  have prob := G.entry_probability j k g l p hp hn hs π₀ hπ
  apply (dist_pi_le_iff he).mpr; intro m
  let i := prestartAddress (q:=q) (j,d) m
  change |scalarClip R (X t i) - momentTable φ (G.cellEntryAtoms j k g l p π₀) m| ≤ e
  apply (clip_error hR (moment_probability_bound φ hφ _ prob.1 prob.2 m)).trans
  have held : X t i=X a i := G.detail_frozen hx j k g l m _ le_rfl
    (fun h => False.elim (h rfl)) ht hend
  rw [held]
  by_cases hz : a=0
  · have hh := G.at_zero j k g l hz
    have init := G.initial_value hx (.inr (.inl ((j,d),m,encodeWord [] (Nat.zero_le q))))
    change X 0 i=_ at init
    rw [hz,init]
    simpa [cellEntryAtoms,show G.cellStart j k g l=0 from hz,initialRow,d,hh.1,hh.2,encodeWord,wordAddress] using he
  · have hp₀ := G.sample_nonnegative j k g l (lt_of_le_of_ne ha (Ne.symm hz))
    have hab : a-2*G.r ≤ a := by linarith only [G.r_pos]
    have samp := prestart_slot R _ _ _ _ _ u X (hx ⟨a,ha⟩) (j,d) m hp₀ hab le_rfl (G.prestart j d)
      (G.prestart_regular j d).continuous.continuousOn φ p hp.continuousOn
      (fun s hmem => source s (hp₀.trans hmem.1) m) (fun s hmem => by
        simp only [prestartAddress,detailAddress,G.clockGate_time,G.clockDecay_time]
        have ct := G.cell_times j k g l
        have hframe : s ∈ Icc (G.groupStart j k g-6*G.r) (G.groupStart j k g+G.groupLength) :=
          ⟨by linarith only [ct.1,hmem.1,G.r_pos],by linarith only [ct.2,hmem.2,G.h_pos]⟩
        have off := (G.detail_strips j k g l).erase_off s hframe (Or.inr
          (by linarith only [ct.1,hmem.1,G.r_pos]))
        simp [gateSignal,decaySignal,encodeWord,wordAddress,ClockSignal.mulConst,d,off])
    change X a i=X (a-2*G.r) i+_ at samp
    rw [samp,cellEntryAtoms,if_neg (show G.cellStart j k g l≠0 from hz)]
    simpa only [a,i,d,add_sub_cancel_right] using G.detail_sample_entry hx he hK hF hres j k g l m (lt_of_le_of_ne ha (Ne.symm hz))

end PredictiveMemory.Cubic.Schedule.Grid
