import PredictiveMemory.CubicPhaseSuppression
import PredictiveMemory.BExperimentBankDesign
import PredictiveMemory.BPhysicalRootDetector

noncomputable section
open Set Real Filter
namespace PredictiveMemory.CubicExperiment.PhaseGate
open ScoreDesign BPhysical Packing

def cutoff := RootDetector.rootRadius/2

theorem cutoff_positive : 0 < cutoff := by norm_num [cutoff,RootDetector.rootRadius,RootDetector.speedFloor,RootDetector.passTime]

structure ArmBounds {a c A : ℝ} {s : Scales a} {N S : ℕ} (F : Table s c A N)
    (D : ScoreDesign s.k S) (r h : ℝ) (u : Input 1) (l : Fin S) (lane : ℝ) (x : ArmTimes s.k) : Prop where
  ideal_abs : |spatial D u l lane x| ≤ 1
  approx_abs : |polynomial F D u l lane x| ≤ exp ((N:ℝ)^r/2)
  missed : cutoff < deviation D u l lane x →
    |spatial D u l lane x| ≤ exp (-((N:ℝ)^h)) ∧
    |polynomial F D u l lane x| ≤ exp ((N:ℝ)^r/2-(N:ℝ)^h)
  short : deviation D u l lane x ≤ cutoff → atLabel x (2*s.k)-atLabel x 0 ≤ RootDetector.passTime →
    |polynomial F D u l lane x-spatial D u l lane x| ≤
      (2*33^(Fintype.card (Site s.k))*245)*(N:ℝ)^(-A)
  endpoints : deviation D u l lane x ≤ cutoff →
    |position u (atLabel x 0)-D.marker l 0| ≤ RootDetector.rootRadius ∧
    |position u (atLabel x (2*s.k))-D.marker l 0| ≤ RootDetector.rootRadius ∧
    |velocity u (atLabel x 0)-lane| ≤ 1/200

theorem design_spatial_eventually {a c A r h : ℝ} (s : Scales a) (hc : 0 < c)
    (he : s.e < r) (hh : h < s.β₀) (hp : 0 < h) (accuracy : ℝ) (R : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (hn : 1 < (N:ℝ)) (hs : 0 < count (2/100) (margin N) (width s N) s.k)
      (F : Table s c A N) (u : Input 1) (l : Fin (count (2/100) (margin N) (width s N) s.k))
      (lane : ℝ) (x : ArmTimes s.k), lane ∈ ({4/100,5/100}:Set ℝ) → x ∈ armEvents s.k →
      ArmBounds F (designAt s (-1/100) (2/100) c accuracy R N hn hs) r h u l lane x := by
  have hb : 1/2 < s.β₀ := (le_max_right ..).trans_lt s.tails.1
  have shrink := (margin_width_tendsto s 1 0 (Nat.zero_le _)).eventually
    (gt_mem_nhds (show 0 < cutoff/22 by positivity [cutoff_positive]))
  have tail := retained_tail hc (by linarith : 0 < s.β₀) s.tails.2.1.le
  filter_upwards [designAt_lanes s c accuracy R,shrink,tail,suppress_eventually s hc cutoff_positive he hh hp,
    SpatialBell.scaled_tail hc hb.le (d:=1) zero_lt_one A] with N settings small ret suppr far hn hs F u l lane x hl hx
  let D := designAt s (-1/100) (2/100) c accuracy R N hn hs
  obtain ⟨w,_,trees⟩ := settings hn hs
  let T := margin N
  let b := deviation D u l lane x
  have t1 : 1 ≤ T := w.margin
  have tr : TreeGeometry D l T := trees l
  have np := zero_lt_one.trans hn
  have w0 : D.width 0=(N:ℝ)⁻¹ := by change (N:ℝ)^(-s.widthExponent 0)=_; rw [s.first_width,rpow_neg np.le,rpow_one]
  have wv : D.velocityWidth=T*(N:ℝ)⁻¹ := by change T*D.width 0=_; rw [w0]
  have small' : 22*(T*D.width 0) ≤ cutoff := by
    change (margin N)^1*width s N 0 < cutoff/22 at small
    rw [pow_one] at small; change 22*(margin N*width s N 0) ≤ _; linarith only [small]
  have sub1 : cutoff ≤ 1/200 := by norm_num [cutoff,RootDetector.rootRadius,RootDetector.speedFloor,RootDetector.passTime]
  have wh := mul_nonneg (zero_le_one.trans t1) (D.width_pos 0 (Nat.zero_le _)).le
  have smallj (j : Fin s.k) : 21*T*D.width j ≤ 1 := by
    have p := mul_le_mul_of_nonneg_left (tr.widths 0 j (Nat.zero_le _) j.isLt.le) (zero_le_one.trans t1)
    linarith only [p,small',sub1,wh]
  let j : Fin s.k := ⟨0,s.depth_pos⟩
  let m : ↥(Calendar.markerSet D) := ⟨(0,D.marker l 0),Calendar.marker_mem D l j⟩
  have mark : D.marker l 0 ∈ Calendar.band D T (.inl m) := by
    change _-5*T*D.width 0 ≤ _ ∧ _ ≤ _+7*T*D.width 0
    constructor <;> linarith only [wh]
  have rootmem := w.geometry.bounds _ mark
  have ctr (i : Fin (2*s.k+1)) : |D.center l 0 i| ≤ 2 := by
    have iv := center_interval tr (zero_le_one.trans t1) s.depth_pos i.val
    change -1/100 ≤ D.marker l 0 ∧ D.marker l 0 ≤ -1/100+2/100 at rootmem
    rw [abs_le]; constructor <;> linarith only [rootmem.1,rootmem.2,iv.1,iv.2,small',sub1,wh]
  have laneval : 4/100 ≤ lane ∧ |lane| ≤ 1 := by
    simp only [mem_insert_iff,mem_singleton_iff] at hl; rcases hl with rfl|rfl <;> norm_num
  have hr (z) : D.bell z ∈ Icc (0:ℝ) 1 := SpatialBell.range_value .. 
  have sp := spatial_le_retained D u l lane x hr
  have hbds := deviation_bound D u l x hx ctr laneval.2
  obtain ⟨absbd,miss⟩ := suppr b hbds
  have rt := retained_bound D u l lane x hr np t1 w0 wv hbds.2 ret
  have sd := (deviation_spec D u l lane x).1
  have gg := higher_growth F D u x hx l tr (zero_le_one.trans t1) (fun i => (sd i).1) (fun i => (sd i).2)
  have all := mul_le_mul rt gg (abs_nonneg _) (exp_pos _).le
  rw [← abs_mul,← polynomial_eq] at all
  have vabs : |velocityBells D u lane x| ≤ 1 := by
    rw [velocityBells,Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => (abs_of_nonneg (hr _).1).le.trans (hr _).2)
  have ra : |retained D u l lane x| ≤ 1 := by
    rw [retained,abs_mul,Finset.abs_prod]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => (abs_of_nonneg (hr _).1).le.trans (hr _).2))).trans vabs
  have ep (hb : b ≤ cutoff) : |position u (atLabel x 0)-D.marker l 0| ≤ RootDetector.rootRadius ∧
      |position u (atLabel x (2*s.k))-D.marker l 0| ≤ RootDetector.rootRadius ∧ |velocity u (atLabel x 0)-lane| ≤ 1/200 := by
    let t := idx (k:=s.k) (2*s.k) le_rfl
    have lo : atLabel x 0=x 0 := by simp [atLabel]
    have hi : atLabel x (2*s.k)=x t := at_idx ..
    have first : D.center l 0 0=D.marker l 0 := by simp [ScoreDesign.center,s.depth_pos.ne]
    have m0 := (sd 0).1.trans hb
    rw [posError,Fin.val_zero,first] at m0
    have M := abs_le.mp ((sd t).1.trans hb)
    have iv := center_interval tr (zero_le_one.trans t1) s.depth_pos t.val
    have half : 2*cutoff=RootDetector.rootRadius := by unfold cutoff; ring
    refine ⟨lo.symm ▸ m0.trans (by linarith only [half,cutoff_positive]),?_,lo.symm ▸ (sd 0).2.trans (hb.trans sub1)⟩
    rw [hi,abs_le]; unfold posError at M
    constructor <;> linarith only [M.1,M.2,iv.1,iv.2,half,wh,small']
  refine ⟨sp.trans ra,all.trans absbd,fun h => ⟨sp.trans (rt.trans (miss h.le).1),all.trans (miss h.le).2⟩,?_,ep⟩
  intro loc dur
  have speed := (abs_le.mp (ep loc).2.2).1
  have p := F.short_product D u l x hx tr t1 rfl rfl (fun z hz => far z (by simpa using hz)) smallj dur
    (by linarith only [speed,laneval.1])
  rw [polynomial,spatial,← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) vabs).trans p

end PredictiveMemory.CubicExperiment.PhaseGate
