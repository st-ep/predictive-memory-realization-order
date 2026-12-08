import PredictiveMemory.LowerPulseSlots
import PredictiveMemory.FiniteOrders
import PredictiveMemory.UpperShift
import Mathlib.Topology.UnitInterval

/-! The real chord of admissible pasts in the one-number construction.
The same chord point represents a given past for *every* continuation. -/

noncomputable section
open Set Metric MeasureTheory
open scoped NNReal
namespace PredictiveMemory.Cubic

private def mixRaw {m : ℕ} (a b : RawInput m) (p : unitInterval) : RawInput m := by
  let val (t : ℝ) : State m := (1 - p.val) • (a.val t).val + p.val • (b.val t).val
  have hK (t : ℝ) : val t ∈ cube m := by
    intro j
    change |(1-p.val)*(a.val t).val j + p.val*(b.val t).val j| ≤ 1
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr p.2.2), abs_of_nonneg p.2.1]
    nlinarith [mul_le_mul_of_nonneg_left ((a.val t).2 j) (sub_nonneg.mpr p.2.2),
      mul_le_mul_of_nonneg_left ((b.val t).2 j) p.2.1]
  exact ⟨fun t => ⟨val t, hK t⟩, ((measurable_const.smul (measurable_subtype_coe.comp a.property)).add
    (measurable_const.smul (measurable_subtype_coe.comp b.property))).subtype_mk⟩

/-- Apply the same mixing parameter to the two complete raw waveforms. -/
def chordPast {m : ℕ} {T : ℝ≥0} (a b : Past m T) (p : unitInterval) : Past m T :=
  pastOf T (mixRaw (pastRep a) (pastRep b) p)

@[simp] theorem chordPast_zero {m : ℕ} {T : ℝ≥0} (a b : Past m T) :
    chordPast a b 0 = a := by
  have e : mixRaw (pastRep a) (pastRep b) 0 = pastRep a := by
    apply Subtype.ext
    funext t
    apply Subtype.ext
    simp [mixRaw]
  rw [chordPast,e]
  exact Quotient.out_eq _

@[simp] theorem chordPast_one {m : ℕ} {T : ℝ≥0} (a b : Past m T) :
    chordPast a b 1 = b := by
  have e : mixRaw (pastRep a) (pastRep b) 1 = pastRep b := by
    apply Subtype.ext
    funext t
    apply Subtype.ext
    simp [mixRaw]
  rw [chordPast,e]
  exact Quotient.out_eq _

theorem chordPast_dist {m : ℕ} {T : ℝ≥0} (a b : Past m T) (p q : unitInterval) :
    pastDist (chordPast a b p) (chordPast a b q) ≤ T * (2 * dist p q) := by
  apply LowerPulse.pastDist_le_of_bound
  intro t _
  let x := ((pastRep a).val t).val
  let y := ((pastRep b).val t).val
  have he : (1-p.val) • x + p.val • y - ((1-q.val) • x + q.val • y) = (p.val - q.val) • (y-x) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change ‖(1-p.val) • x + p.val • y - ((1-q.val) • x + q.val • y)‖ ≤ _
  rw [he,norm_smul]
  have hb : ‖y-x‖ ≤ 2 := (norm_sub_le _ _).trans (by
    linarith [control_norm_le_one ((pastRep a).val t), control_norm_le_one ((pastRep b).val t)])
  simpa [Subtype.dist_eq, dist_eq_norm, mul_comm] using mul_le_mul_of_nonneg_left hb (norm_nonneg (p.val - q.val))

/-- At a fixed cut and for any finite nonempty list of pasts, one input
chord contains a representative of every listed past up to output error
`2*δ`, simultaneously for all future inputs and all observation times. -/
theorem finite_chord {n m : ℕ} {P : Ensemble n m} {δ : ℝ} (h : StaticFeasible P δ 1)
    {T : ℝ≥0} {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → Past m T) :
    ∃ i j : ι, ∀ k : ι, ∃ p : unitInterval, ∀ v t,
      |cutOutput P T (a k) v t - cutOutput P T (chordPast (a i) (a j) p) v t| ≤ 2*δ := by
  classical
  obtain ⟨E,D,hE,_,herr⟩ := h
  let f := fun i => E T (a i) 0
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image f Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image f Finset.univ_nonempty
  let F (p : unitInterval) := E T (chordPast (a i) (a j) p) 0
  have hc : Continuous F := by
    apply Metric.continuous_iff.mpr
    intro p η hη
    obtain ⟨d,hd,h⟩ := hE T (chordPast (a i) (a j) p) η hη
    have hpos : 0 < 2*(T:ℝ)+1 := by positivity
    refine ⟨d/(2*T+1),div_pos hd hpos,fun q hq => ?_⟩
    have hdist := chordPast_dist (a i) (a j) p q
    have hsmall := (lt_div_iff₀ hpos).mp hq
    rw [dist_comm q p] at hsmall
    have hnear := h (chordPast (a i) (a j) q) (hdist.trans_lt (by nlinarith [dist_nonneg (x:=p) (y:=q)]))
    rw [dist_comm] at hnear
    exact (dist_le_pi_dist _ _ 0).trans_lt hnear
  refine ⟨i,j,fun k => ?_⟩
  have hb : f k ∈ Icc (F 0) (F 1) := by
    simpa [F,f] using And.intro (hi k (Finset.mem_univ k)) (hj k (Finset.mem_univ k))
  obtain ⟨p,hp⟩ := intermediate_value_univ (0:unitInterval) 1 hc hb
  have em : E T (chordPast (a i) (a j) p) = E T (a k) := by
    ext l
    simpa [Subsingleton.elim l (0 : Fin 1)] using hp
  refine ⟨p, fun v t => ?_⟩
  have h₁ := abs_le.mp (herr T (a k) v t)
  have h₂ := abs_le.mp (herr T (chordPast (a i) (a j) p) v t)
  rw [em] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- An eligible population has an encoder of dimension exactly one available,
including when its least feasible dimension is zero. -/
theorem scalar_handoff_of_order_le_one {n m : ℕ} {P : Ensemble n m} {δ : ℝ}
    (hδ : 0 ≤ δ) (hs : staticOrder P δ ≤ 1) : StaticFeasible P δ 1 := by
  classical
  let hex : ∃ r, StaticFeasible P δ r :=
    ⟨_,Predictor.static_of_online ((ensemble_exact_online P).mono hδ)⟩
  change memoryOrder _ ≤ 1 at hs
  rw [memoryOrder_eq_find hex] at hs
  have hdim : Nat.find hex ≤ 1 := ENat.coe_le_coe.mp hs
  have h := Nat.find_spec hex
  rcases (by omega : Nat.find hex = 0 ∨ Nat.find hex = 1) with hz | ho
  · rw [hz] at h
    obtain ⟨q,hq⟩ := (staticFeasible_zero_iff_constant P δ).mp h
    exact ⟨fun _ _ => 0, fun _ _ _ => q, fun _ _ _ hη => ⟨1,zero_lt_one,fun _ _ => by simpa using hη⟩,
      fun _ _ => continuousOn_const, fun T a v t => hq (concat T a v) (T+t)⟩
  · rwa [ho] at h

private def silent {m : ℕ} : RawInput m :=
  ⟨fun _ => ⟨0,zero_mem_cube m⟩,measurable_const⟩

private theorem reached_silent {n m : ℕ} (U : NormalizedUnit n m) (T : ℝ≥0) :
    LowerPulse.reached U (pastOf T silent) = 0 := by
  let a : Past m T := pastOf T silent
  let u := inputOf (pastRep a)
  have h₁ : (inputRep u).val =ᵐ[volume.restrict (Ici (0 : ℝ))] (pastRep a).val :=
    Quotient.mk_out (s := inputSetoid m _) _
  have h₂ : (pastRep a).val =ᵐ[volume.restrict (Icc 0 (T:ℝ))] silent.val :=
    Quotient.mk_out (s := inputSetoid m _) _
  have hpre : (inputRep u).val =ᵐ[volume.restrict (Icc 0 (T:ℝ))] (pastRep a).val :=
    ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self h₁
  have hu := hpre.trans h₂
  apply LowerPulse.unit_endpoint_unique U (y := fun _ => 0) (U.initial ..)
    (by rw [U.initial]; exact zero_mem_cube _) (U.solves 0 (zero_mem_cube _) u T)
  intro t ht
  have he : (fun s => U.field 0 ((inputRep u).val s)) =ᵐ[volume.restrict (Icc 0 t)] fun _ => 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hu] with s hs
    rw [hs]
    ext j
    change U.drift 0 j + ∑ i, (0:State m) i * U.actuator i 0 j = 0
    simp [U.drift_rest]
  exact ⟨(integrable_zero _ _ _).congr he.symm,by rw [integral_congr_ae he]; simp⟩

/-- Left padding by a zero input synchronizes finitely many cuts. It preserves
the actual state of each unit, hence every future observation. -/
private theorem pad_past {n m : ℕ} (P : Ensemble n m) {T S : ℝ≥0} (hTS : T ≤ S)
    (a : Past m T) : ∃ b : Past m S, ∀ i, LowerPulse.reached (P.unit i) b = LowerPulse.reached (P.unit i) a := by
  let A := S-T
  let v := inputOf (pastRep a)
  let u := concat A (pastOf A silent) v
  refine ⟨historyOf S u,fun i => ?_⟩
  let U := P.unit i
  have h := LowerPulse.concat_at_cut U S (historyOf S u) (Upper.shiftInput u S)
  rw [Upper.concat_shift] at h
  have hp := LowerPulse.concat_state U A (pastOf A silent) v T
  have hA : A+T=S := tsub_add_cancel_of_le hTS
  have hz : (⟨LowerPulse.reached U (pastOf A silent),LowerPulse.reached_mem U _⟩ : Control n) =
      ⟨0,zero_mem_cube n⟩ := Subtype.ext (reached_silent U A)
  have htraj := congrArg (fun z : Control n => U.trajectory z.val z.property v T) hz
  rw [← NNReal.coe_add,hA] at hp
  exact h.symm.trans (hp.trans htraj)

def endpoints {n m : ℕ} (P : Ensemble n m) (a : (T : ℝ≥0) × Past m T) :
    Fin P.population → State n := fun i => LowerPulse.reached (P.unit i) a.2

theorem test_difference {n m : ℕ} (P : Ensemble n m) (a b : (T : ℝ≥0) × Past m T)
    {d : ℝ} (hd : 0 ≤ d) (h : dist (endpoints P a) (endpoints P b) ≤ d) (v : Input m) (t : ℝ≥0) :
    |cutOutput P a.1 a.2 v t - cutOutput P b.1 b.2 v t| ≤ 160*(Real.sqrt n*d) := by
  let x (i : Fin P.population) : Control n := ⟨endpoints P a i,LowerPulse.reached_mem _ _⟩
  let y (i : Fin P.population) : Control n := ⟨endpoints P b i,LowerPulse.reached_mem _ _⟩
  let blk : Upper.Block m := ⟨t,v⟩
  rw [LowerPulse.cutOutput_eq_weighted_future,LowerPulse.cutOutput_eq_weighted_future]
  apply Upper.mean_readout_error P (fun i => Upper.advance (P.unit i) blk (x i))
    (fun i => Upper.advance (P.unit i) blk (y i))
  intro i
  apply (Upper.advance_contracts _ _ _ _).trans
  apply (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.exp_le_one_iff.mpr (by
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.coe_nonneg) (by norm_num)))).trans
  apply Upper.coord_to_euclidean hd
  intro j
  exact (dist_le_pi_dist _ _ j).trans ((dist_le_pi_dist (endpoints P a) (endpoints P b) i).trans h)

/-- The real part of Lemma G.1. A single input chord at a fixed cut covers
all reachable histories to `3*δ` in every future test. Its duration may depend
on the finite population. Left padding its finite net is exact. -/
theorem representative_chord {n m : ℕ} (P : Ensemble n m) {δ : ℝ} (hδ : 0 < δ)
    (hs : staticOrder P δ ≤ 1) :
    ∃ (H : ℝ≥0) (a b : Past m H), ∀ (T : ℝ≥0) (c : Past m T), ∃ p : unitInterval, ∀ v t,
      |cutOutput P T c v t - cutOutput P H (chordPast a b p) v t| ≤ 3*δ := by
  classical
  let C := 160*(Real.sqrt n + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  let d := δ/C
  have hd : 0 < d := div_pos hδ hC
  let S := range (endpoints P)
  have hbound : S ⊆ closedBall 0 1 := by
    rintro x ⟨c,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
      control_norm_le_one ⟨endpoints P c i,LowerPulse.reached_mem _ _⟩
  obtain ⟨A,hAS,hfin,hcover⟩ := finite_approx_of_totallyBounded
    ((isCompact_closedBall 0 1).totallyBounded.subset hbound) d hd
  have near (c : (T : ℝ≥0) × Past m T) : ∃ x ∈ A, dist (endpoints P c) x < d := by
    simpa using hcover (mem_range_self c)
  obtain ⟨_,hx,_⟩ := near ⟨0,pastOf 0 silent⟩
  letI : Nonempty A := ⟨⟨_,hx⟩⟩
  letI := hfin.fintype
  choose past hp using fun x : A => hAS x.property
  let H := Finset.univ.sup (fun x : A => (past x).1)
  choose hist hh using fun x : A => pad_past P
    (show (past x).1 ≤ H from Finset.le_sup (f:=fun x : A => (past x).1) (Finset.mem_univ x)) (past x).2
  obtain ⟨i,j,hm⟩ := finite_chord (scalar_handoff_of_order_le_one hδ.le hs) hist
  refine ⟨H,hist i,hist j,fun T c => ?_⟩
  obtain ⟨x,hx,hnear⟩ := near ⟨T,c⟩
  let k : A := ⟨x,hx⟩
  obtain ⟨p,hch⟩ := hm k
  refine ⟨p,fun v t => ?_⟩
  have he : endpoints P ⟨H,hist k⟩ = x := (funext (hh k)).trans (hp k)
  have h := test_difference P ⟨T,c⟩ ⟨H,hist k⟩ hd.le (he ▸ hnear.le) v t
  have hbudget : 160*(Real.sqrt n*d) ≤ δ := by
    have hdc : d*C=δ := div_mul_cancel₀ _ hC.ne'
    dsimp [C] at hdc
    linarith only [hdc,hd]
  apply (abs_sub_le _ (cutOutput P H (hist k) v t) _).trans
  linarith only [h.trans hbudget,hch v t]

end PredictiveMemory.Cubic
