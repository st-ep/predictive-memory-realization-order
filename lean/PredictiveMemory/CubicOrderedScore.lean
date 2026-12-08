import PredictiveMemory.CubicEndpointIntegral
import PredictiveMemory.BPhysicalMass

/-! Identifying the real score with four time-ordered integrations. The
write and read each retain all their independent internal label variables. -/
noncomputable section
open Set MeasureTheory Real Filter
open scoped NNReal
namespace PredictiveMemory.CubicExperiment.ScoreDesign
variable {k S : ℕ}

def armSet (k : ℕ) (h : ℝ) : Set (ArmTimes k) := {x | x ∈ armEvents k ∧ atLabel x (2*k) ≤ h}

theorem armSet_meas (k : ℕ) (h : ℝ) : MeasurableSet (armSet k h) := by
  unfold armSet armEvents atLabel
  simp only [setOf_and,setOf_forall]
  measurability

theorem domain_arms (t : ℝ) (w r : ArmTimes k) :
    (w,r) ∈ domain k t ↔ r ∈ armSet k t ∧ w ∈ armSet k (atLabel r 0) := by
  constructor
  · rintro ⟨h0,hw,ht,h⟩
    exact ⟨⟨⟨h0.trans (((h 0).1.1.trans (h 0).1.2).trans hw),fun i => (h i).2⟩,ht⟩,
      ⟨⟨h0,fun i => (h i).1⟩,hw⟩⟩
  · rintro ⟨⟨⟨_,hr⟩,ht⟩,⟨⟨h0,hw⟩,hp⟩⟩
    exact ⟨h0,hp,ht,fun i => ⟨hw i,hr i⟩⟩

def buildArm : (k : ℕ) → 0 < k → ℝ → ℝ → Endpoint.Internal (2*k-1) → ArmTimes k
  | 0, hk => False.elim (Nat.lt_irrefl _ hk)
  | _+1, _ => Endpoint.assemble _

theorem armSet_integral (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) (f : ArmTimes k → ℝ) (hf : IntegrableOn f (armSet k t)) :
    (∫ x in armSet k t, f x) = ∫ e in (0:ℝ)..t, ∫ s in (0:ℝ)..e,
      ∫ p in Icc (fun _ : Fin (2*k-1) => s) (fun _ => e), f (buildArm k hk s e p) := by
  cases k with
  | zero => omega
  | succ n =>
    have dom : armSet (n+1) t = Endpoint.portion (2*(n+1)-1) t := by
      ext x
      change ((0 ≤ atLabel x 0 ∧ ∀ i, atLabel x 0 ≤ x i ∧ x i ≤ atLabel x (2*(n+1))) ∧ atLabel x (2*(n+1)) ≤ t) ↔ _
      rw [atLabel_last]
      have zero : atLabel x 0=x 0 := by simp [atLabel]
      rw [zero]
      change ((_ ∧ _) ∧ _) ↔ _ ∧ _ ∧ _
      tauto
    rw [dom] at hf ⊢
    exact Endpoint.integral_portion ht f hf

@[simp] theorem build_first (hk : 0 < k) (s t : ℝ) (p : Endpoint.Internal (2*k-1)) :
    atLabel (buildArm k hk s t p) 0 = s := by
  cases k with
  | zero => omega
  | succ n => simpa only [atLabel,Nat.zero_mod,Fin.mk_zero,buildArm] using Endpoint.assemble_zero (2*(n+1)-1) s t p

@[simp] theorem build_last (hk : 0 < k) (s t : ℝ) (p : Endpoint.Internal (2*k-1)) :
    atLabel (buildArm k hk s t p) (2*k) = t := by
  rw [atLabel_last]
  cases k with
  | zero => omega
  | succ n => exact Endpoint.assemble_last _ s t p

def armMarked (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lane : ℝ) (x : ArmTimes k) :=
  D.arm u l lane x * terminalMark u (atLabel x (2*k))

def armBox (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lane s t : ℝ) :=
  ∫ p in Icc (fun _ : Fin (2*k-1) => s) (fun _ => t), D.armMarked u l lane (buildArm k D.depth_pos s t p)

private def writeUntil (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (r : ℝ) :=
  ∫ w in armSet k r, D.delay (r-atLabel w (2*k))*D.armMarked u l (4/100) w

private theorem write_integrable (D : ScoreDesign k S) (u : Input 1) (l : Fin S) {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun w => D.delay (r-atLabel w (2*k))*D.armMarked u l (4/100) w) (armSet k r) := by
  let B := timeBox (2*k+1) r
  let G := fun w : ArmTimes k => D.delay (r-atLabel w (2*k))*D.arm u l (4/100) w
  have ha : Continuous (D.arm u l (4/100)) := by
    have hs := D.span_cont
    unfold arm atLabel
    exact ((hs.comp (by fun_prop)).abs).mul (continuous_finset_prod _ (fun i _ => D.cont_label u l _ i))
  have cG : Continuous G := by have hd := D.delay_cont; unfold G atLabel; fun_prop
  have kB : IsCompact B := isCompact_Icc
  have sub : armSet k r ⊆ B := fun w hw => ⟨fun i => hw.1.1.trans (hw.1.2 i).1,fun i => (hw.1.2 i).2.trans hw.2⟩
  obtain ⟨M,hM⟩ := kB.bddAbove_image cG.abs.continuousOn
  have ib : IntegrableOn (fun w => G w*terminalMark u (atLabel w (2*k))) B := by
    have hm := measurable_mark u
    apply Integrable.mono' (integrableOn_const (C:=M*10) kB.measure_ne_top) ((cG.measurable.mul (hm.comp (measurable_pi_apply _))).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ:=volume) kB.measurableSet] with w hw
    have m := hM (mem_image_of_mem _ hw)
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul m (abs_mark u _ (hw.1 _)) (abs_nonneg _) ((abs_nonneg _).trans m)
  simpa only [G,armMarked,mul_assoc] using ib.mono_set sub

private theorem inner_write (D : ScoreDesign k S) (u : Input 1) (l : Fin S) {r : ℝ} (hr : 0 ≤ r) :
    D.writeUntil u l r = ∫ tw in (0:ℝ)..r, D.delay (r-tw) * ∫ rw in (0:ℝ)..tw, D.armBox u l (4/100) rw tw := by
  rw [writeUntil,armSet_integral D.depth_pos hr _ (D.write_integrable u l hr)]
  apply intervalIntegral.integral_congr
  intro tw _
  dsimp only
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro rw _
  simp only [build_last,integral_const_mul,armBox]

private def outerRead (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (t : ℝ) (r : ArmTimes k) :=
  (D.smoothing (t-atLabel r (2*k))*D.writeUntil u l (atLabel r 0))*D.armMarked u l (5/100) r

private theorem read_slice (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (t : ℝ≥0) (r : ArmTimes k) :
    (∫ w, (domain k t).indicator (D.integrand u l t) (w,r)) =
      (armSet k t).indicator (D.outerRead u l t) r := by
  by_cases hr : r ∈ armSet k t
  · rw [indicator_of_mem hr,outerRead,writeUntil]
    let W := armSet k (atLabel r 0)
    let f := fun w => D.delay (atLabel r 0-atLabel w (2*k))*D.armMarked u l (4/100) w
    let C := D.smoothing (t-atLabel r (2*k))*D.armMarked u l (5/100) r
    calc _ = ∫ w, C*(W.indicator f w) := by
            apply integral_congr_ae
            filter_upwards [] with w
            by_cases hw : w ∈ W
            · rw [indicator_of_mem ((domain_arms _ _ _).mpr ⟨hr,hw⟩),indicator_of_mem hw]
              dsimp [C,f,integrand,kernelProduct,armMarked]; ring
            · rw [indicator_of_notMem (fun h => hw ((domain_arms _ _ _).mp h).2),indicator_of_notMem hw,mul_zero]
         _ = _ := by rw [integral_const_mul,integral_indicator (armSet_meas ..)]; dsimp [C,f,W]; ring
  · rw [indicator_of_notMem hr]
    apply integral_eq_zero_of_ae
    exact ae_of_all _ (fun w => indicator_of_notMem (fun h => hr ((domain_arms _ _ _).mp h).1) _)

theorem ordered_leaf (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (t : ℝ≥0) :
    (∫ x in domain k t,D.integrand u l t x) =
    ∫ tr in (0:ℝ)..t, D.smoothing (t-tr)*∫ rr in (0:ℝ)..tr,
      D.armBox u l (5/100) rr tr*(∫ tw in (0:ℝ)..rr, D.delay (rr-tw)*∫ rw in (0:ℝ)..tw, D.armBox u l (4/100) rw tw) := by
  let F := (domain k t).indicator (D.integrand u l t)
  have iF : Integrable F ((volume : Measure (ArmTimes k)).prod volume) :=
    (integrable_indicator_iff (domain_closed k t).measurableSet).mpr (D.integrable_integrand u l t)
  have ri := iF.integral_prod_right.congr (ae_of_all _ (D.read_slice u l t))
  rw [← integral_indicator (domain_closed k t).measurableSet]
  change (∫ x, F x ∂(volume : Measure (ArmTimes k)).prod volume) = _
  rw [integral_prod_symm F iF]
  simp_rw [show ∀ r, (∫ w, F (w,r)) = (armSet k t).indicator (D.outerRead u l t) r from D.read_slice u l t]
  rw [integral_indicator (armSet_meas ..)]
  apply (armSet_integral D.depth_pos t.2 (D.outerRead u l t) ((integrable_indicator_iff (armSet_meas ..)).mp ri)).trans
  apply intervalIntegral.integral_congr
  intro tr htr
  dsimp only
  rw [uIcc_of_le t.2] at htr
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro rr hrr
  rw [uIcc_of_le htr.1] at hrr
  simp only [outerRead,build_first,build_last,integral_const_mul,armBox]
  rw [D.inner_write u l hrr.1]; unfold armBox; ring

end PredictiveMemory.CubicExperiment.ScoreDesign
