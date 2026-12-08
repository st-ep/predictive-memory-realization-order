import PredictiveMemory.CubicPhysicalKernels
import PredictiveMemory.BPhysicalReturnRow

noncomputable section
open Real Filter Set
namespace PredictiveMemory.CubicExperiment.PhaseGate
open ScoreDesign Packing BPhysical

def start {k : ℕ} (x : ArmTimes k) := atLabel x 0
def finish {k : ℕ} (x : ArmTimes k) := atLabel x (2*k)
def duration {k : ℕ} (x : ArmTimes k) := finish x-start x

theorem duration_nonneg {k : ℕ} {x : ArmTimes k} (hx : x ∈ armEvents k) : 0 ≤ duration x := by
  apply sub_nonneg.mpr
  exact (hx.2 (idx (2*k) le_rfl)).1.trans_eq (at_idx x (2*k) le_rfl).symm

def ends (w r : ℝ) (b : Bool) : ℝ := if b then r else w

/-- The approximation is evaluated against actual return tests on the
two specified spans. Each table may depend on the root of the leaf. -/
structure ReturnBounds (N : ℕ) (r γ α root : ℝ) (p : ℕ) (P : ReturnRows.Table) : Prop where
  mass : P.mass ≤ exp N
  size : ∀ u (l t : Bool → ℝ), (∀ a, 0 ≤ l a) → (∀ a, l a ≤ t a) →
    (∀ a, t a-l a ≤ (N:ℝ)^2) → |P.eval u l t| ≤ exp ((N:ℝ)^r)
  error : ∀ u (l t : Bool → ℝ), (∀ a, 0 ≤ l a) → (∀ a, l a ≤ t a) →
    (∀ a, t a-l a ≤ (N:ℝ)^2) →
    |P.eval u l t - RootDetector.test p root ((N:ℝ)^γ) u (l false) (t false) *
      RootDetector.test p root ((N:ℝ)^γ) u (l true) (t true)| ≤ exp (-((N:ℝ)^α))

def both (f : ℝ → ℝ) (g : ℝ → ℝ) := f (4/100)*g (5/100)

theorem comparison_eventually {a c A r h : ℝ} (s : Scales a) (hc : 0 < c) (hA : 0 < A)
    (he : s.e < r) (hr : 0 < r) (hrh : r < h) (hβ : h < s.β₀) (hα : h < s.α)
    (hg : h < (1+s.γ)/2) (accuracy : ℝ) (R : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (hn : 1 < (N:ℝ)) (hs : 0 < count (2/100) (margin N) (width s N) s.k)
      (F : Table s c (A+2) N) (u : Input 1) (l : Fin (count (2/100) (margin N) (width s N) s.k))
      (w v : ArmTimes s.k) (p : ℕ) (P : ReturnRows.Table),
      let D := designAt s (-1/100) (2/100) c accuracy R N hn hs
      w ∈ armEvents s.k → v ∈ armEvents s.k → ReturnBounds N r s.γ s.α (D.marker l 0) p P →
      |D.span (duration w)*D.span (duration v)*
          P.eval u (ends (start w) (start v)) (ends (finish w) (finish v))*
          (polynomial F D u l (4/100) w*polynomial F D u l (5/100) v) -
        |D.span (duration w)| * |D.span (duration v)| *
          (spatial D u l (4/100) w*spatial D u l (5/100) v)| ≤
        (N:ℝ)^(-A)*exp (-(duration w+duration v)/2) := by
  let C : ℝ := 2*33^(Fintype.card (Site s.k))*245
  have hh1 := hβ.trans s.tails.2.1
  have ker := span_regimes s.span.1 (s.span.2.2.1.trans s.span.2.2.2.2.2) hg (A:=A+1)
  have arms := design_spatial_eventually (A:=A+2) s hc he hβ (hr.trans hrh) accuracy R
  have comp := tendsto_natCast_atTop_atTop.eventually (SpanPoint.all_span_comparison hr hrh hh1 hA)
  filter_upwards [arms,ker,comp,eventually_ge_atTop ⌈3*(C:ℝ)⌉₊,eventually_ge_atTop 2]
    with N ar ks cmp big N₂ hn hs F u l w v p P
  intro D hw hv hb
  obtain ⟨iw,pw,mw,sw,ew⟩ := ar hn hs F u l (4/100) w (by simp) hw
  obtain ⟨iv,pv,mv,sv,ev⟩ := ar hn hs F u l (5/100) v (by simp) hv
  let L := ends (start w) (start v)
  let U := ends (finish w) (finish v)
  have dw := duration_nonneg hw
  have dv := duration_nonneg hv
  have nn := zero_lt_one.trans hn
  have t0 : RootDetector.passTime ≤ (N:ℝ)^2 := by
    have n_sq := one_le_pow₀ hn.le (n:=2)
    norm_num [RootDetector.passTime] at ⊢; linarith only [n_sq]
  have ng : RootDetector.passTime ≤ (N:ℝ)^s.γ := by
    have n_g := one_le_rpow hn.le s.span.1.le
    norm_num [RootDetector.passTime] at ⊢; linarith only [n_g]
  have ng2 : (N:ℝ)^s.γ ≤ (N:ℝ)^2 := by
    rw [← rpow_natCast (N:ℝ) 2]
    apply rpow_le_rpow_of_exponent_le hn.le; norm_num; linarith only [s.span.2.2.1,s.span.2.2.2.2.2]
  have hl (b) : 0 ≤ L b := by cases b <;> first | exact hw.1 | exact hv.1
  have hu (b) : L b ≤ U b := by cases b <;> first | exact sub_nonneg.mp dw | exact sub_nonneg.mp dv
  let x : SpanPoint := ⟨⟨duration w,dw⟩,⟨duration v,dv⟩,D.span (duration w),D.span (duration v),
    spatial D u l (4/100) w*spatial D u l (5/100) v,polynomial F D u l (4/100) w*polynomial F D u l (5/100) v,
    P.eval u L U,deviation D u l (4/100) w ≤ cutoff ∧ deviation D u l (5/100) v ≤ cutoff⟩
  have len (b) : U b-L b ≤ x.longest := by cases b <;> first | exact le_max_left .. | exact le_max_right ..
  have k := SpanPoint.kernel_bounds (E:=D.span) (rpow_nonneg nn.le (-(A+1))) (fun z hz => (ks z hz).1)
    (fun z hz => (ks z hz).2.1) (fun z hz => (ks z hz).2.2.1) (fun z hz => (ks z hz).2.2.2)
    x rfl rfl
  have one := zero_le_one (α:=ℝ)
  have rex := (exp_pos ((N:ℝ)^r/2)).le
  have errTest (lq : x.longest ≤ (N:ℝ)^2) := hb.error u L U hl hu fun b => (len b).trans lq
  have eH : exp (-((N:ℝ)^s.α)) ≤ exp (-((N:ℝ)^h)) := exp_le_exp.mpr (neg_le_neg (rpow_le_rpow_of_exponent_le hn.le hα.le))
  have localTests (lc : x.localized) (sz : x.longest ≤ (N:ℝ)^s.γ) := And.intro
    (RootDetector.localized p (D.marker l 0) ((N:ℝ)^s.γ) u (a:=L false) (b:=U false) hw.1 (hu false) ((len false).trans sz)
      (lane:=4/100) (by simp) (ew lc.1).2.2 (ew lc.1).1 (ew lc.1).2.1)
    (RootDetector.localized p (D.marker l 0) ((N:ℝ)^s.γ) u (a:=L true) (b:=U true) hv.1 (hu true) ((len true).trans sz)
      (lane:=5/100) (by simp) (ev lc.2).2.2 (ev lc.2).1 (ev lc.2).2.1)
  apply cmp x RootDetector.passTime ((N:ℝ)^s.γ) t0
  refine ⟨k.1,k.2.1,k.2.2.1,k.2.2.2,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (abs_mul ..).le.trans (mul_le_one₀ iw (abs_nonneg _) iv)
  · apply (abs_mul ..).le.trans (mul_le_mul pw pv (abs_nonneg _) rex |>.trans_eq ?_)
    rw [← exp_add]; congr 1; ring
  · intro off; change ¬(_ ∧ _) at off; push_neg at off
    rw [show x.spatial=_*_ by rfl,abs_mul]
    by_cases miss : cutoff < deviation D u l (4/100) w
    · exact (mul_le_of_le_one_right (abs_nonneg _) iv).trans (mw miss).1
    · exact (mul_le_of_le_one_left (abs_nonneg _) iw).trans (mv (off (le_of_not_gt miss))).1
  · intro off; change ¬(_ ∧ _) at off; push_neg at off
    rw [show x.polynomial=_*_ by rfl,abs_mul]
    by_cases miss : cutoff < deviation D u l (4/100) w
    · apply (mul_le_mul (mw miss).2 pv (abs_nonneg _) (exp_pos _).le).trans_eq
      rw [← exp_add]; congr 1; ring
    · apply (mul_le_mul pw (mv (off (le_of_not_gt miss))).2 (abs_nonneg _) rex).trans_eq
      rw [← exp_add]; congr 1; ring
  · intro lc sh
    let e := C*(N:ℝ)^(-(A+2))
    have werr : |polynomial F D u l (4/100) w-spatial D u l (4/100) w| ≤ e := sw lc.1 ((len false).trans sh.le)
    have verr : |polynomial F D u l (5/100) v-spatial D u l (5/100) v| ≤ e := sv lc.2 ((len true).trans sh.le)
    have npay : 3*C ≤ (N:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr big)
    have E : 3*e ≤ (N:ℝ)^(-(A+1)) := by
      dsimp only [e]; rw [show -(A+2)=-(A+1)-1 by ring,rpow_sub nn,rpow_one]
      calc 3*(C*((N:ℝ)^(-(A+1))/N)) = 3*C*(N:ℝ)^(-(A+1))/N := by ring
           _ ≤ _ := (div_le_iff₀ nn).mpr (by rw [mul_comm _ (N:ℝ)]; exact mul_le_mul_of_nonneg_right npay (rpow_nonneg nn.le _))
    have e0 : 0 ≤ e := by dsimp [e,C]; positivity
    have e1 : e ≤ 1 := by linarith only [E,rpow_le_one_of_one_le_of_nonpos hn.le (show -(A+1) ≤ 0 by linarith),e0]
    have pb : |polynomial F D u l (5/100) v| ≤ 2 := by
      have tri := abs_sub_le (polynomial F D u l (5/100) v) (spatial D u l (5/100) v) 0
      simp only [sub_zero] at tri
      exact tri.trans ((add_le_add (verr.trans e1) iv).trans (by norm_num))
    apply (ScoreDesign.mul_change ..).trans
    exact (add_le_add (mul_le_mul werr pb (abs_nonneg _) e0) (mul_le_mul iw verr (abs_nonneg _) one)).trans
      ((by linarith : e*2+1*e ≤ 3*e).trans E)
  · apply (P.bound u L U hl hu).trans
    apply (mul_le_mul_of_nonneg_right hb.mass (exp_pos _).le).trans
    rw [← exp_add]; apply exp_le_exp.mpr
    change (N:ℝ)+(duration w+duration v)/8192 ≤ N+(duration w+duration v)/8
    linarith only [dw,dv]
  · intro hmax; exact hb.size u L U hl hu fun b => (len b).trans hmax
  · intro lc sh
    have z := localTests lc (sh.le.trans ng)
    have e := errTest (sh.le.trans t0)
    rw [z.1.1 ((len false).trans_lt sh),z.2.1 ((len true).trans_lt sh),one_mul] at e
    exact e.trans eH
  · intro lc large sz
    have z := localTests lc sz
    have e := errTest (sz.trans ng2)
    rcases le_max_iff.mp large with hw | hv
    · rw [z.1.2 hw,zero_mul,sub_zero] at e; exact e.trans eH
    · rw [z.2.2 hv,mul_zero,sub_zero] at e; exact e.trans eH

end PredictiveMemory.CubicExperiment.PhaseGate
