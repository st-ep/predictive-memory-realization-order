import PredictiveMemory.CubicRecentPair
import PredictiveMemory.CubicEarlyHandoff

/-! Translation of all free time variables at a genuine cut, including the
exceptional null sets of the terminal input samples. -/
noncomputable section
open Set MeasureTheory Real Filter
open scoped NNReal
namespace PredictiveMemory.CubicExperiment.ScoreDesign
variable {k S : ℕ}

def freeOrigin (k : ℕ) (T : ℝ) : RateTimes k := (fun _ => T,fun _ => T)

theorem atLabel_last (x : ArmTimes k) : atLabel x (2*k) = x (Fin.last (2*k)) := by
  unfold atLabel
  congr 1
  apply Fin.ext
  exact Nat.mod_eq_of_lt (by omega)

theorem translated_join (T : ℝ) (p : RateTimes k) (t : ℝ) :
    joinTimes k (freeOrigin k T+p,T+t) = shiftPair T (joinTimes k (p,t)) := by
  apply Prod.ext
  · rfl
  · funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · change (joinTimes k (freeOrigin k T+p,T+t)).2 (Fin.last _) = T+(joinTimes k (p,t)).2 (Fin.last _)
      simp only [← atLabel_last,terminal_joinTimes]
    · change (joinTimes k (freeOrigin k T+p,T+t)).2 i.castSucc = T+(joinTimes k (p,t)).2 i.castSucc
      rw [join_read_internal,join_read_internal]; rfl

theorem freeBox_size {t : ℝ} (ht : 0 ≤ t) :
    volume.real (freeBox k t) = t^(4*k+1) := by
  have box (n : ℕ) : volume.real (timeBox n t) = t^n := by
    simpa only [timeBox,measureReal_def,Pi.zero_apply,sub_zero,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      using Real.volume_Icc_pi_toReal (a := (0 : Fin n → ℝ)) (b := fun _ => t) (fun _ => ht)
  change ((volume : Measure (ArmTimes k)).prod volume).real (timeBox _ t ×ˢ timeBox _ t) = _
  rw [measureReal_prod_prod,box,box,← pow_add]
  congr 1; omega

def sliceValue (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (t : ℝ) (p : RateTimes k) : ℝ :=
  D.signedPair u l (joinTimes k (p,t))

theorem slice_int (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (t price : ℝ)
    (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1) (hspan : ∀ z, 0 ≤ z → |D.span z| ≤ exp (-z))
    (hdelay : ∀ z, 0 ≤ z → |D.delay z| ≤ exp (price-z)) : Integrable (D.sliceValue u l t) := by
  let B := freeBox k t
  let C := 100*(crudeArm k)^2*exp price
  have c : 0 ≤ C := by unfold C; positivity
  have kB : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hi : Integrable (B.indicator (fun _ => C)) := (integrable_indicator_iff kB.measurableSet).mpr
    (continuousOn_const.integrableOn_compact kB)
  have m := (D.signedPair_meas u l).comp ((joinTimes k).measurable.comp (measurable_id.prodMk (measurable_const (a := t))))
  apply hi.mono' m.aestronglyMeasurable
  filter_upwards [] with p
  change |D.signedPair u l (joinTimes k (p,t))| ≤ _
  by_cases mem : joinTimes k (p,t) ∈ pairEvents k
  · rw [Set.indicator_of_mem (free_supported p t mem)]
    obtain ⟨_,w,_⟩ := free_between p t mem
    have h := D.pair_crude u l hB hspan hdelay _ mem
    simp only [terminal_joinTimes,join_write] at h
    exact h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [(w 0).1,(w 0).2])) (by positivity))
  · rw [signedPair,Set.indicator_of_notMem mem,abs_zero]
    exact Set.indicator_nonneg (fun _ _ => c) _

theorem oldSlice_int (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (t L price : ℝ)
    (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1) (hspan : ∀ z, 0 ≤ z → |D.span z| ≤ exp (-z))
    (hdelay : ∀ z, 0 ≤ z → |D.delay z| ≤ exp (price-z)) : Integrable (D.oldSlice u l t L) := by
  have h := (D.slice_int u l t price hB hspan hdelay).indicator
    (measurableSet_le (by unfold atLabel; fun_prop : Measurable (fun p : RateTimes k => atLabel p.1 0)) (measurable_const (a:=t-L)))
  exact h

theorem future_mark_pair (T : ℝ≥0) (a : Past 1 T) (v : Input 1) :
    ∀ᵐ t : ℝ, ∀ᵐ p : RateTimes k, ∀ s ∈ ({atLabel p.1 (2*k),t} : Set ℝ), 0 ≤ s →
      |terminalMark (concat T a v) (T+s)-terminalMark v s| ≤ 9*exp (-s) := by
  let i : Fin (2*k+1) := Fin.last (2*k)
  have hm := mark_after_cut T a v
  have he := (Measure.quasiMeasurePreserving_eval (fun _ : Fin (2*k+1) => (volume : Measure ℝ)) i).tendsto_ae hm
  have hf := (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := (volume : Measure (Fin (2*k) → ℝ)))).tendsto_ae he
  filter_upwards [hm] with t ht
  filter_upwards [hf] with p hp
  intro s hs
  rcases hs with h|h
  · simpa only [h,atLabel_last,i] using hp
  · exact (Set.mem_singleton_iff.mp h) ▸ ht

end PredictiveMemory.CubicExperiment.ScoreDesign
