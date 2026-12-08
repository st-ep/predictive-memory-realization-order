import PredictiveMemory.BUpperSlotCyclesUse
import PredictiveMemory.BUpperSlotCyclesSpeed
import PredictiveMemory.BUpperScheduleTapers

/-! The actual word coordinates read during a cell or after that cell
has closed. The same error bound applies at a partial observation. -/
noncomputable section
open Set Metric MeasureTheory Real
open scoped NNReal Topology
namespace PredictiveMemory.Cubic.Schedule.Grid
variable {B q D : ℕ} (G : Grid B)

theorem clip_error {R x y : ℝ} (hR : 1 ≤ R) (hy : |y| ≤ 1) : |scalarClip R x-y| ≤ |x-y| := by
  have h := (scalarClip_lip R).dist_le_mul x y
  simpa only [Real.dist_eq,scalarClip_fix hR hy,NNReal.coe_one,one_mul] using h

theorem effective_end (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (l : Fin B) {t : ℝ}
    (ht : G.cellStart j k g l ≤ t) (he : t ≤ G.start j k+2*G.H) :
    let a := G.cellStart j k g l
    let d := (G.duration j (cell g l) t).val
    a+d ≤ t ∧ (a+d=t ∨ a+d=a+G.h) ∧ d ≤ G.h := by
  dsimp only
  have hlo := (G.group_times j k g).1.trans (G.cell_times j k g l).1
  rw [G.duration_eq j _ k ⟨hlo.trans ht,he⟩,←G.relativeCell j k g l,max_eq_right (le_min (sub_nonneg.mpr ht) G.h_pos.le)]
  rcases le_total (t-G.cellStart j k g l) G.h with h|h
  · rw [min_eq_left h]
    exact ⟨by linarith,Or.inl (by ring),h⟩
  · rw [min_eq_right h]
    exact ⟨by linarith,Or.inr rfl,le_rfl⟩

variable {K F R e : ℝ}
  {mom : Clock q B D × State (registerCount q B D) → State D}
  {summary : Clock q B D × State (registerCount q B D) → State (registerCount q B D)}
  {u : Input 1} {v : State D} {X : ℝ → State (registerCount q B D)}
  (hx : G.RecorderPath K F R mom summary u (initialRegisters v) X)
  (hR : 1 ≤ R) (hK : 0 ≤ K) (hF : 0 ≤ F) (he : 0 ≤ e)
  (hres : ∀ i t, 0 ≤ t → exp (-F)*|X t i| ≤ e)

include hx hK hF he hres hR in
theorem coarse_recorded (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (l : Fin B) {t : ℝ}
    (ht : G.cellStart j k g l ≤ t) (hend : t ≤ G.start j k+2*G.H)
    (lat : Fin 3) (w : List (Fin 3)) (hw : (lat::w).length ≤ q) :
    let a := G.cellStart j k g l
    let d := (G.duration j (cell g l) t).val
    |clipRegister R (X t) (coarseAddress (j,cell g l) (encodeWord (lat::w) hw))-
      wordMoment (inputRep u) (fun _ => 1) a (lat::w) (d+a)| ≤ (lat::w).length*(e+2*G.w) := by
  let a := G.cellStart j k g l
  let c := cell g l
  let d := (G.duration j c t).val
  have hv := G.effective_end j k g l ht hend
  have ha : 0 ≤ a := ((G.start_nonneg j k).trans (G.group_times j k g).1).trans (G.cell_times j k g l).1
  have htime : a+d ∈ Icc a (a+G.h) := ⟨le_add_of_nonneg_right (G.duration j c t).2.1,by linarith only [hv.2.2]⟩
  let i := coarseAddress (D:=D) (j,c) (encodeWord (lat::w) hw)
  have hhold : X t i = X (a+d) i := by
    rcases hv.2.1 with h|h
    · change a+d=t at h;rw [h]
    · change a+d=a+G.h at h; rw [h]
      exact G.coarse_frozen hx j k g l _ (h ▸ hv.1) hend
  have hraw := coarse_slot_error hR _ _ _ _ _ u X (hx ⟨a+G.h,add_nonneg ha G.h_pos.le⟩) (j,c) ha G.h_pos.le G.h_le le_rfl he
    (by linarith only [G.w_pos] : 0 ≤ 2*G.w) (G.coarse j c) (G.coarse_regular j c).continuous
    (fun s => by rw [abs_of_nonneg (G.coarse_bounds j c s).1]; exact (G.coarse_bounds j c s).2)
    (G.coarse_omission j k c (G.relativeCell j k g l).ge (le_add_of_nonneg_right G.h_pos.le)
      (by rw [←G.relativeCell]))
    (fun m vs hm s hs => by
      simp only [coarseAddress]; rw [G.clockGate_time,G.clockDecay_time]
      change G.coarse j c s=G.coarse j c s ∧ F*G.idle j s=0
      have ha' := (G.group_times j k g).1.trans (G.cell_times j k g l).1
      have he' := (G.cell_times j k g l).2.trans (G.group_times j k g).2
      rw [G.idle_active j k ⟨ha'.trans hs.1,hs.2.trans he'⟩,mul_zero];exact ⟨rfl,rfl⟩)
    (fun m vs hm => G.coarse_entry hx he hK hF hres j k g l _) lat w hw (a+d) htime
  have hid := (wordMoment_bound (inputRep u) G.h_pos.le (a:=a) (moment:=fun _ => (1:ℝ))
    (fun _ _ => by norm_num) (lat::w) (a+d) htime).trans (pow_le_one₀ G.h_pos.le G.h_le)
  change |scalarClip R (X t i)-wordMoment (inputRep u) (fun _ => 1) a (lat::w) (d+a)| ≤ _
  rw [hhold,add_comm d a]
  exact (clip_error hR hid).trans hraw

include hx hK hF he hres hR in
theorem detail_recorded (j : Fin 3) (k : ℕ) (g : Fin (2*B)) (l : Fin B) {t : ℝ}
    (ht : G.cellStart j k g l ≤ t) (hend : t ≤ G.groupStart j k g+G.groupLength)
    (m : Fin D) (M : ℝ → ℝ) (hM : ∀ s t, IntervalIntegrable M volume s t)
    (hsource : ∀ s, 0 ≤ s → M s=mom (G.clockPhase K F s,clipRegister R (X s)) m)
    (hbound : ∀ s, 0 ≤ s → |M s| ≤ 1)
    (lat : Fin 3) (w : List (Fin 3)) (hw : (lat::w).length ≤ q) :
    let a := G.cellStart j k g l
    let d := (G.duration j (cell g l) t).val
    |clipRegister R (X t) (detailAddress (j,detail g l) m (encodeWord (lat::w) hw))-
      wordMoment (inputRep u) M a (lat::w) (a+d)| ≤ (lat::w).length*(e+2*G.w) := by
  let a := G.cellStart j k g l
  let d := (G.duration j (cell g l) t).val
  let l' := detail g l
  have hv := G.effective_end j k g l ht (hend.trans (G.group_times j k g).2)
  have ha : 0 ≤ a := ((G.start_nonneg j k).trans (G.group_times j k g).1).trans (G.cell_times j k g l).1
  have htime : a+d ∈ Icc a (a+G.h) := ⟨le_add_of_nonneg_right (G.duration j _ t).2.1,by linarith only [hv.2.2]⟩
  let i := detailAddress (j,l') m (encodeWord (lat::w) hw)
  have hhold : X t i=X (a+d) i := by
    rcases hv.2.1 with h|h
    · change a+d=t at h;rw [h]
    · change a+d=a+G.h at h;rw [h]
      exact G.detail_frozen hx j k g l m _ (le_add_of_nonneg_right G.h_pos.le) (fun _ => le_rfl) (h ▸ hv.1) hend
  let χ := fun s => min (G.record j l' s) 1
  have hχ : Continuous χ := (G.record_regular j l').continuous.min continuous_const
  have bound s : |χ s| ≤ 1 := by
    rw [abs_of_nonneg (le_min (G.record_nonneg j l' s) zero_le_one)];exact min_le_right .. 
  have hs' (s : ℝ) (hs : s ∈ Icc a (a+G.h)) :
      s ∈ Icc (G.groupStart j k g-6*G.r) (G.groupStart j k g+G.groupLength) := by
    have HH := G.cell_times j k g l
    exact ⟨by linarith only [HH.1,hs.1,G.r_pos],hs.2.trans HH.2⟩
  have hχeq (s : ℝ) (hs : s ∈ Icc a (a+G.h)) : χ s=G.record j l' s :=
    min_eq_left (((G.detail_strips j k g l).record_bounds s (hs' s hs)).2)
  have strip : (∫ s in a..(a+G.h), |1-χ s|) ≤ 2*G.w := by
    rw [intervalIntegral.integral_congr (g:=fun s => |1-G.record j l' s|) (by
      rw [uIcc_of_le (le_add_of_nonneg_right G.h_pos.le)];intro s hs;change |1-χ s|=|1-G.record j l' s|;rw [hχeq s hs])]
    exact G.detail_omission j k g l le_rfl (le_add_of_nonneg_right G.h_pos.le) le_rfl
  have hraw := detailed_slot_error hR _ _ _ _ _ u X (hx ⟨a+G.h,add_nonneg ha G.h_pos.le⟩) (j,l') m ha G.h_pos.le G.h_le le_rfl he
    (by linarith only [G.w_pos] : 0 ≤ 2*G.w) χ hχ bound strip M hM
    (fun s hs => hbound s (ha.trans hs.1)) (fun s hs => hsource s (ha.trans hs.1))
    (fun j' vs hw' s hs => by
      simp only [detailAddress];rw [G.clockGate_time,G.clockDecay_time]
      have hne : (encodeWord (j'::vs) hw').val ≠ 0 := by simp [encodeWord,wordAddress]
      have off := (G.detail_strips j k g l).erase_off s (hs' s hs) (Or.inr
        (by linarith only [hs.1,(G.cell_times j k g l).1,G.r_pos]))
      simp [gateSignal,decaySignal,ClockSignal.mulConst,hne,hχeq s hs,l',off])
    (fun j' vs hw' => G.detail_word_entry hx he hK hF hres j k g l m _ (by simp [encodeWord,wordAddress]))
    lat w hw (a+d) htime
  have hid := (wordMoment_bound (inputRep u) G.h_pos.le (a:=a) (moment:=M) (fun s hs => hbound s (ha.trans hs.1))
    (lat::w) (a+d) htime).trans (pow_le_one₀ G.h_pos.le G.h_le)
  change |scalarClip R (X t i)-wordMoment (inputRep u) M a (lat::w) (a+d)| ≤ _
  rw [hhold]
  exact (clip_error hR hid).trans hraw

end PredictiveMemory.Cubic.Schedule.Grid
