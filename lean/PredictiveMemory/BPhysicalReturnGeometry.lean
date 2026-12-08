import PredictiveMemory.CubicAddress

/-! Positive traversals of a detector section by the actual two physical
addresses. The controls need only be measurable, so the estimates use the
global derivative of position and the Lipschitz inequality for velocity. -/

noncomputable section
open Set Real
namespace PredictiveMemory.BPhysical.ReturnGeometry
open CubicExperiment

private theorem pos_cont (u : Input 1) : Continuous (position u) :=
  continuous_iff_continuousAt.mpr fun t => (position_hasDerivAt u t).continuousAt

/-- Displacement on a subinterval with a uniform lower velocity. -/
theorem move (u : Input 1) {p q c : ℝ} (hpq : p ≤ q)
    (hv : ∀ t ∈ Icc p q, c ≤ velocity u t) :
    2*c*(q-p) ≤ position u q-position u p := by
  apply (convex_Icc p q).mul_sub_le_image_sub_of_le_deriv (pos_cont u).continuousOn
    (fun t _ => (position_hasDerivAt u t).differentiableAt.differentiableWithinAt) _ p
    (left_mem_Icc.mpr hpq) q (right_mem_Icc.mpr hpq) hpq
  intro t ht
  rw [(position_hasDerivAt u t).deriv]
  linarith [hv t (interior_subset ht)]

theorem speed (u : Input 1) {p t c δ : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t)
    (hv : c+2*δ ≤ velocity u p) (hd : |t-p| ≤ δ) : c ≤ velocity u t := by
  have h := (abs_le.mp (velocity_lipschitz u hp ht)).1
  linarith

/-- A full positive crossing lying in the span, with both endpoints attained. -/
structure Crossing (u : Input 1) (a b L R c : ℝ) where
  entry : ℝ
  exitTime : ℝ
  first : a ≤ entry
  last : exitTime ≤ b
  ordered : entry < exitTime
  left : position u entry = L
  right : position u exitTime = R
  forward : ∀ t ∈ Icc entry exitTime, c ≤ velocity u t

namespace Crossing

theorem inside {u : Input 1} {a b L R c : ℝ} (C : Crossing u a b L R c) (hc : 0 ≤ c)
    {t : ℝ} (ht : t ∈ Icc C.entry C.exitTime) : position u t ∈ Icc L R := by
  have h₁ := move u ht.1 fun q hq => C.forward q ⟨hq.1,hq.2.trans ht.2⟩
  have h₂ := move u ht.2 fun q hq => C.forward q ⟨ht.1.trans hq.1,hq.2⟩
  rw [C.left] at h₁
  rw [C.right] at h₂
  constructor <;> nlinarith [mul_nonneg hc (sub_nonneg.mpr ht.1),mul_nonneg hc (sub_nonneg.mpr ht.2)]

theorem duration {u : Input 1} {a b L R c : ℝ} (C : Crossing u a b L R c) (hc : 0 < c) :
    C.exitTime-C.entry ≤ (R-L)/(2*c) := by
  apply (le_div_iff₀ (by positivity : 0 < 2*c)).mpr
  simpa [C.left,C.right,mul_comm] using move u C.ordered.le C.forward

end Crossing

/-- Any event in the interior of the section at sufficiently positive velocity
belongs to a full crossing. Both ends of the span lie to the left. Clipping the
backward search at the start of the span includes startup. -/
theorem crossing_of_event (u : Input 1) {a b t L R c δ : ℝ} (ha : 0 ≤ a)
    (ht : t ∈ Icc a b) (hs : position u t ∈ Ioo L R)
    (hla : position u a ≤ L) (hlb : position u b ≤ L)
    (hc : 0 < c) (hd : 0 < δ) (hw : R-L ≤ 2*c*δ)
    (hv : c+2*δ ≤ velocity u t) :
    ∃ C : Crossing u a b L R c, t ∈ Icc C.entry C.exitTime := by
  let p := max a (t-δ)
  have hp : p ≤ t := max_le ht.1 (by linarith)
  have hpa : a ≤ p := le_max_left .. 
  have hpd : t-δ ≤ p := le_max_right ..
  have velo {q : ℝ} (hq : 0 ≤ q) (h₁ : t-δ ≤ q) (h₂ : q ≤ t+δ) : c ≤ velocity u q :=
    speed u (ha.trans ht.1) hq hv (abs_le.mpr ⟨by linarith,by linarith⟩)
  have hleft : position u p ≤ L := by
    by_cases h : t-δ ≤ a
    · simpa [p,max_eq_left h] using hla
    · have hp' : p = t-δ := max_eq_right (le_of_not_ge h)
      have hmove := move u hp fun q hq => velo (ha.trans (hpa.trans hq.1)) (hpd.trans hq.1) (by linarith [hq.2])
      rw [hp'] at hmove ⊢
      linarith [hs.2]
  have hb : t+δ ≤ b := by
    by_contra! h
    have hmove := move u ht.2 fun q hq => velo (ha.trans (ht.1.trans hq.1)) (by linarith [hq.1]) (hq.2.trans h.le)
    nlinarith [hs.1,mul_nonneg hc.le (sub_nonneg.mpr ht.2)]
  have hright : R ≤ position u (t+δ) := by
    have hmove := move u (le_add_of_nonneg_right hd.le : t ≤ t+δ) fun q hq =>
      velo (ha.trans (ht.1.trans hq.1)) (by linarith [hq.1]) hq.2
    linarith [hs.1]
  obtain ⟨e,he,heL⟩ := intermediate_value_Icc hp (pos_cont u).continuousOn ⟨hleft,hs.1.le⟩
  obtain ⟨f,hf,hfR⟩ := intermediate_value_Icc (le_add_of_nonneg_right hd.le : t ≤ t+δ)
    (pos_cont u).continuousOn ⟨hs.2.le,hright⟩
  have hef : e < f := by
    have h := he.2.trans hf.1
    exact lt_of_le_of_ne h fun eq => (lt_trans hs.1 hs.2).ne (heL.symm.trans ((congrArg (position u) eq).trans hfR))
  exact ⟨⟨e,f,hpa.trans he.1,hf.2.trans hb,hef,heL,hfR,fun q hq =>
    velo (ha.trans (hpa.trans (he.1.trans hq.1))) (hpd.trans (he.1.trans hq.1)) (hq.2.trans hf.2)⟩,he.2,hf.1⟩

/-- A localized entrance gives strictly increasing position for the first
`τ` units of time. A localized short span stays strictly left of the section;
a long span traverses the entire section on this first pass. -/
theorem first_pass (u : Input 1) {a b x r d τ c : ℝ} (ha : 0 ≤ a)
    (hd : 0 < d) (hdr : d < r) (hτ : 0 < τ) (hc : 0 < c)
    (hreach : 6*r ≤ 2*c*τ) (hv : c+2*τ ≤ velocity u a)
    (hstart : |position u a-x| ≤ r) (hend : |position u b-x| ≤ r) :
    (b-a < τ → ∀ t ∈ Icc a b, position u t < x+4*r-d) ∧
    (τ ≤ b-a → ∃ C : Crossing u a b (x+4*r-d) (x+4*r+d) c, C.exitTime ≤ a+τ) := by
  have velo {q : ℝ} (hq : q ∈ Icc a (a+τ)) : c ≤ velocity u q :=
    speed u ha (ha.trans hq.1) hv (by rw [abs_of_nonneg (sub_nonneg.mpr hq.1)]; linarith [hq.2])
  constructor
  · intro h t ht
    have hm := move u ht.2 fun q hq => velo ⟨ht.1.trans hq.1,by linarith [hq.2]⟩
    nlinarith [(abs_le.mp hend).2,mul_nonneg hc.le (sub_nonneg.mpr ht.2)]
  · intro h
    have hai : a ≤ a+τ := le_add_of_nonneg_right hτ.le
    have hfinish := move u hai fun _ hq => velo hq
    have hs := abs_le.mp hstart
    have hlow : x+4*r-d ∈ Icc (position u a) (position u (a+τ)) := ⟨by linarith [hs.2],by linarith [hs.1]⟩
    have hhi : x+4*r+d ∈ Icc (position u a) (position u (a+τ)) := ⟨by linarith [hs.2],by linarith [hs.1]⟩
    obtain ⟨e,he,heL⟩ := intermediate_value_Icc hai (pos_cont u).continuousOn hlow
    obtain ⟨f,hf,hfR⟩ := intermediate_value_Icc hai (pos_cont u).continuousOn hhi
    have hef : e < f := by
      by_contra! hu
      have hm := move u hu fun q hq => velo ⟨hf.1.trans hq.1,hq.2.trans he.2⟩
      rw [hfR,heL] at hm
      nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hu)]
    exact ⟨⟨e,f,he.1,by linarith [hf.2],hef,heL,hfR,fun q hq => velo ⟨he.1.trans hq.1,hq.2.trans hf.2⟩⟩,hf.2⟩

end PredictiveMemory.BPhysical.ReturnGeometry
