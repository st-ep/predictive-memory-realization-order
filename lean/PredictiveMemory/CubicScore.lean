import PredictiveMemory.CubicAddress

/-! The auxiliary score of Appendix I on genuine scalar input histories.
The single product integral is the box and four outer integrations together.
Only the two ends of each arm are ordered; internal times may permute. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators NNReal
namespace PredictiveMemory.CubicExperiment

/-- Centers are indexed by leaf and level. Leaves sharing a tree node use
the same centers when instantiating the design. The packing and decay estimates
are separate mathematical requirements on the selected design. -/
structure ScoreDesign (k S : ℕ) where
  depth_pos : 0 < k
  leaves_pos : 0 < S
  width : ℕ → ℝ
  width_pos : ∀ j ≤ k, 0 < width j
  marker : Fin S → ℕ → ℝ
  bridge : Fin S → ℕ → ℝ
  daughter : Fin S → ℕ → ℝ
  velocityWidth : ℝ
  velocityWidth_pos : 0 < velocityWidth
  bell : ℝ → ℝ
  span : ℝ → ℝ
  delay : ℝ → ℝ
  smoothing : ℝ → ℝ
  bell_cont : Continuous bell
  span_cont : Continuous span
  delay_cont : Continuous delay
  smoothing_cont : Continuous smoothing

namespace ScoreDesign
variable {k S : ℕ}
abbrev ArmTimes (k : ℕ) := Fin (2*k+1) → ℝ
abbrev Times (k : ℕ) := ArmTimes k × ArmTimes k

def atLabel (x : ArmTimes k) (j : ℕ) : ℝ :=
  x ⟨j % (2*k+1),Nat.mod_lt _ (by omega)⟩

def center (D : ScoreDesign k S) (l : Fin S) (j q : ℕ) : ℝ :=
  if j = k then D.daughter l j
  else if q = 2*j then D.marker l j
  else if q = 2*j+1 then D.bridge l j else D.daughter l j

/-- A marker and a bridge share their actual integration variables in every
occurrence in all descendant gates. -/
def label (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lane : ℝ)
    (x : ArmTimes k) (q : Fin (2*k+1)) : ℝ :=
  D.bell ((position u (x q) - D.center l 0 q) / D.width 0) *
  D.bell ((velocity u (x q) - lane) / D.velocityWidth) *
  (∏ j : Fin k, if 2*(j.val+1) ≤ q.val then
    let r := atLabel x (2*j.val)
    let z := atLabel x (2*j.val+1)
    let reference := position u r + velocity u r - velocity u z
    D.bell ((position u (x q) - reference -
      (D.center l (j.val+1) q - D.marker l j.val)) / D.width (j.val+1)) else 1) *
  (if q.val < 2*k then 2*velocity u (x q) else 1)

def arm (D : ScoreDesign k S) (u : Input 1) (l : Fin S)
    (lane : ℝ) (x : ArmTimes k) : ℝ :=
  |D.span (atLabel x (2*k) - atLabel x 0)| * ∏ q, D.label u l lane x q

def terminalMark (u : Input 1) (t : ℝ) : ℝ :=
  Bilinear.signal u t - 6*velocity u t - 2*position u t

/-- The sets of integration enforce Rw ≤ tw ≤ Rr ≤ tr ≤ t, with each
internal event anywhere between the corresponding R and terminal time. -/
def domain (k : ℕ) (t : ℝ) : Set (Times k) :=
  {x | 0 ≤ atLabel x.1 0 ∧ atLabel x.1 (2*k) ≤ atLabel x.2 0 ∧
    atLabel x.2 (2*k) ≤ t ∧
    ∀ i, (atLabel x.1 0 ≤ x.1 i ∧ x.1 i ≤ atLabel x.1 (2*k)) ∧
      (atLabel x.2 0 ≤ x.2 i ∧ x.2 i ≤ atLabel x.2 (2*k))}

/-- All restrictions on the event times are closed half-spaces. -/
theorem domain_closed (k : ℕ) (t : ℝ) : IsClosed (domain k t) := by
  unfold domain atLabel
  simp only [setOf_and, setOf_forall]
  repeat' first | apply IsClosed.inter | apply isClosed_iInter; intro i
  all_goals apply isClosed_le <;> fun_prop

def kernelProduct (D : ScoreDesign k S) (u : Input 1) (l : Fin S)
    (t : ℝ) (x : Times k) : ℝ :=
  D.arm u l (4/100) x.1 * D.delay (atLabel x.2 0 - atLabel x.1 (2*k)) *
    D.arm u l (5/100) x.2 * D.smoothing (t - atLabel x.2 (2*k))

def integrand (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (t : ℝ) (x : Times k) : ℝ :=
  D.kernelProduct u l t x * terminalMark u (atLabel x.1 (2*k)) * terminalMark u (atLabel x.2 (2*k))

def score (D : ScoreDesign k S) (u : Input 1) (t : ℝ≥0) : ℝ :=
  ∑ l, ∫ x in domain k t, D.integrand u l t x

theorem cont_label (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lane : ℝ)
    (q : Fin (2*k+1)) : Continuous (fun x => D.label u l lane x q) := by
  have hp : Continuous (position u) := continuous_iff_continuousAt.mpr (fun t => (position_hasDerivAt u t).continuousAt)
  have hv := velocity_continuous u
  have hB := D.bell_cont
  unfold label atLabel
  apply Continuous.mul
  · apply Continuous.mul
    · fun_prop
    · apply continuous_finset_prod
      intro i _
      split_ifs <;> fun_prop
  · split_ifs <;> fun_prop

theorem cont_product (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (t : ℝ) :
    Continuous (D.kernelProduct u l t) := by
  have ha (lane : ℝ) : Continuous (D.arm u l lane) := by
    unfold arm atLabel
    apply Continuous.mul
    · exact (D.span_cont.comp (by fun_prop)).abs
    · exact continuous_finset_prod _ (fun q _ => D.cont_label u l lane q)
  have hdelay := D.delay_cont
  have hs := D.smoothing_cont
  unfold kernelProduct atLabel; fun_prop

theorem measurable_mark (u : Input 1) : Measurable (terminalMark u) := by
  have hp : Continuous (position u) := continuous_iff_continuousAt.mpr (fun t => (position_hasDerivAt u t).continuousAt)
  have hsig : Measurable (Bilinear.signal u) :=
    (measurable_pi_apply 0).comp (measurable_subtype_coe.comp (inputRep u).property)
  have hv := (velocity_continuous u).measurable
  unfold terminalMark; fun_prop

theorem abs_mark (u : Input 1) (t : ℝ) (ht : 0 ≤ t) : |terminalMark u t| ≤ 10 := by
  obtain ⟨h₁,h₂⟩ := address_bounds u ht
  have hu := Bilinear.signal_bound u t
  unfold terminalMark position velocity
  rw [abs_le] at hu h₁ h₂ ⊢
  constructor <;> linarith [hu.1,hu.2,h₁.1,h₁.2,h₂.1,h₂.2]

/-- The defining integrals are genuine finite Lebesgue integrals for all
measurable inputs; no fallback value of the Bochner integral is used. -/
theorem integrable_integrand (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (t : ℝ≥0) :
    IntegrableOn (D.integrand u l t) (domain k t) := by
  let box : Set (Times k) := Icc 0 ((fun _ => (t:ℝ)),(fun _ => (t:ℝ)))
  have hbox : IsCompact box := isCompact_Icc
  have hsub : domain k t ⊆ box := by
    rintro x ⟨h0,hwr,ht,h⟩
    have hleft := (h ⟨(2*k)%(2*k+1),Nat.mod_lt _ (by omega)⟩).1.1
    have hright := (h ⟨0%(2*k+1),Nat.mod_lt _ (by omega)⟩).2.2
    change atLabel x.1 0 ≤ atLabel x.1 (2*k) at hleft
    change atLabel x.2 0 ≤ atLabel x.2 (2*k) at hright
    exact ⟨⟨fun i => h0.trans (h i).1.1,fun i => h0.trans (hleft.trans (hwr.trans (h i).2.1))⟩,
      ⟨fun i => (h i).1.2.trans (hwr.trans (hright.trans ht)), fun i => (h i).2.2.trans ht⟩⟩
  apply IntegrableOn.mono_set _ hsub
  obtain ⟨M,hM⟩ := hbox.bddAbove_image (D.cont_product u l t).abs.continuousOn
  have hcore := (D.cont_product u l t).measurable
  have hmark := measurable_mark u
  apply Integrable.mono' (g := fun _ => M * 10 * 10) (integrableOn_const hbox.measure_ne_top)
    (by unfold integrand atLabel; apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Times k))) isClosed_Icc.measurableSet] with x hx
  rw [Real.norm_eq_abs, integrand, abs_mul, abs_mul]
  have hm := hM (mem_image_of_mem _ hx)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hm (abs_mark u _ (hx.1.1 _)) (abs_nonneg _)
    ((abs_nonneg _).trans hm)) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (abs_mark u _ (hx.1.2 _)) (by linarith [(abs_nonneg _).trans hm]))

end ScoreDesign
end PredictiveMemory.CubicExperiment
