import PredictiveMemory.UpperBanks
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Locally Lipschitz cell gates and a continuous blend of three banks.
The first window starts at time zero. The extra startup weight belongs
to that same bank. -/
noncomputable section
open Set Metric MeasureTheory Real
open scoped NNReal
namespace PredictiveMemory.Upper

def centers (period center : ℝ) : Set ℝ := range (fun k : ℕ => center+period*k)

def gateTrain (period center radius width t : ℝ) : ℝ :=
  max 0 (min 1 ((radius-infDist t (centers period center))/width))

theorem gateTrain_regular (p c r w : ℝ) : LocallyLipschitz (gateTrain p c r w) := by
  have h := (LocallyLipschitz.const r).sub (lipschitz_infDist_pt (centers p c)).locallyLipschitz
  exact (((show ContDiff ℝ 1 (fun x : ℝ => x/w) by fun_prop).locallyLipschitz.comp h).const_min 1).const_max 0

theorem gateTrain_bounds (p c r w t : ℝ) : 0 ≤ gateTrain p c r w t ∧ gateTrain p c r w t ≤ 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

theorem gateTrain_one {p c r w t : ℝ} (hw : 0 < w) (k : ℕ)
    (ht : |t-(c+p*k)| ≤ r-w) : gateTrain p c r w t = 1 := by
  have hd : infDist t (centers p c) ≤ |t-(c+p*k)| := infDist_le_dist_of_mem ⟨k,rfl⟩
  have hw' : 1 ≤ (r-infDist t (centers p c))/w := (le_div_iff₀ hw).2 (by linarith)
  simp [gateTrain,min_eq_left hw']

theorem gateTrain_zero {p c r w t : ℝ} (hw : 0 < w)
    (ht : ∀ k : ℕ, r ≤ |t-(c+p*k)|) : gateTrain p c r w t = 0 := by
  have hd : r ≤ infDist t (centers p c) := (le_infDist (range_nonempty _)).mpr
    (by rintro _ ⟨k,rfl⟩; exact ht k)
  apply max_eq_left
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd) hw.le)

/-- During one full period, only this period's copy of each cell can record. -/
theorem gateTrain_outside_cell {p center radius width t : ℝ} (hp : 0 < p) (hw : 0 < width)
    (hc₁ : radius ≤ center) (hc₂ : center+radius ≤ p) (k : ℕ)
    (hlo : p*k ≤ t) (hhi : t ≤ p*(k+1:ℕ))
    (outside : t ≤ center+p*k-radius ∨ center+p*k+radius ≤ t) :
    gateTrain p center radius width t = 0 := by
  apply gateTrain_zero hw
  intro l
  rcases lt_trichotomy l k with hl|rfl|hl
  · have hkl : (l:ℝ)+1 ≤ k := by exact_mod_cast hl
    exact (by linarith [mul_le_mul_of_nonneg_left hkl hp.le] : radius ≤ t-(center+p*l)).trans (le_abs_self _)
  · rcases outside with h|h
    · exact (by linarith : radius ≤ -(t-(center+p*l))).trans (neg_le_abs _)
    · exact (by linarith : radius ≤ t-(center+p*l)).trans (le_abs_self _)
  · have hkl : (k:ℝ)+1 ≤ l := by exact_mod_cast hl
    push_cast at hhi
    exact (by linarith [mul_le_mul_of_nonneg_left hkl hp.le] : radius ≤ -(t-(center+p*l))).trans (neg_le_abs _)

/-- Tapering both ends costs at most twice the strip width in L¹. -/
theorem cell_strip_budget {a b w : ℝ} (hw : 0 ≤ w) (hw' : a+2*w ≤ b)
    (g : ℝ → ℝ) (hc : Continuous g) (hb : ∀ t, 0 ≤ g t ∧ g t ≤ 1)
    (hcore : ∀ t ∈ Icc (a+w) (b-w), g t = 1) :
    (∫ s in a..b, |1-g s|) ≤ 2*w := by
  let f := fun s => |1-g s|
  have hf : Continuous f := (continuous_const.sub hc).abs
  have hs {x y : ℝ} (hxy : x ≤ y) : (∫ s in x..y, f s) ≤ y-x := by
    have h := intervalIntegral.integral_mono_on (μ:=volume) hxy (hf.intervalIntegrable x y) (intervalIntegrable_const (c:=(1:ℝ)))
      (fun s _ => by dsimp [f]; rw [abs_of_nonneg (by linarith [(hb s).2])]; linarith [(hb s).1])
    simpa using h
  have hzero : (∫ s in (a+w)..(b-w), f s) = 0 := by
    have he : EqOn f (fun _ => 0) (uIcc (a+w) (b-w)) := by
      rw [uIcc_of_le (by linarith)]
      intro s hr; simp [f,hcore s hr]
    rw [intervalIntegral.integral_congr he,intervalIntegral.integral_zero]
  change (∫ s in a..b, f s) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable a (a+w))
    (hf.intervalIntegrable (a+w) b), ← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (a+w) (b-w)) (hf.intervalIntegrable (b-w) b),hzero]
  linarith [hs (by linarith : a ≤ a+w), hs (by linarith : b-w ≤ b)]

def rawBlend (H : ℝ) (j : Fin 3) (t : ℝ) :=
  max 0 (3*H/4 - infDist t (centers (3*H) (j*H+5*H/4))) +
    if j=0 then max 0 (H-t) else 0

theorem rawBlend_continuous (H : ℝ) (j : Fin 3) : Continuous (rawBlend H j) := by
  unfold rawBlend
  split_ifs <;> fun_prop (disch:=first | exact continuous_infDist_pt)

theorem rawBlend_nonneg (H : ℝ) (j : Fin 3) (t : ℝ) : 0 ≤ rawBlend H j t := by
  unfold rawBlend; split_ifs <;> positivity

private theorem mod_bank (k : ℕ) : (⟨k%3,Nat.mod_lt _ (by decide)⟩ : Fin 3).val + 3*(k/3) = k :=
  Nat.mod_add_div k 3

theorem rawBlend_cover {H : ℝ} (hH : 0 < H) (t : ℝ) : ∃ j : Fin 3, 0 < rawBlend H j t := by
  by_cases ht : t < H
  · refine ⟨0,?_⟩
    unfold rawBlend
    rw [if_pos rfl]
    exact add_pos_of_nonneg_of_pos (le_max_left ..) (lt_max_of_lt_right (sub_pos.mpr ht))
  · let k := ⌊t/H⌋₊-1
    have hq : 1 ≤ ⌊t/H⌋₊ := Nat.floor_pos.mpr ((one_le_div hH).2 (le_of_not_gt ht))
    have hk : ⌊t/H⌋₊ = k+1 := by dsimp [k]; omega
    have hlow := Nat.floor_le (div_nonneg (hH.le.trans (le_of_not_gt ht)) hH.le)
    have hhigh := Nat.lt_floor_add_one (t/H)
    rw [hk] at hlow hhigh
    push_cast at hlow hhigh
    let j : Fin 3 := ⟨k%3,Nat.mod_lt _ (by decide)⟩
    have hsplit : (j:ℝ)+3*(k/3:ℕ) = (k:ℝ) := by exact_mod_cast mod_bank k
    let c := (j:ℝ)*H+5*H/4
    have hcenter : c+(3*H)*(k/3:ℕ) = k*H+5*H/4 := by dsimp [c]; nlinarith [congrArg (· * H) hsplit]
    have hd : infDist t (centers (3*H) c) ≤ |t-(k*H+5*H/4)| := by
      rw [← hcenter]; exact infDist_le_dist_of_mem ⟨k/3,rfl⟩
    have hclose : |t-(k*H+5*H/4)| < 3*H/4 := by
      rw [abs_lt]; constructor <;> linarith [(le_div_iff₀ hH).1 hlow,(div_lt_iff₀ hH).1 hhigh]
    refine ⟨j,?_⟩
    change 0 < max 0 (3*H/4 - infDist t (centers (3*H) c)) + _
    apply add_pos_of_pos_of_nonneg
    · exact lt_max_of_lt_right (by linarith)
    · split_ifs <;> positivity

/-- Every positive bank weight is either for the true startup or for a
window whose age lies strictly between H/2 and 2H. -/
theorem rawBlend_window {H t : ℝ} (j : Fin 3) (h : 0 < rawBlend H j t) :
    (j = 0 ∧ t < H) ∨ ∃ k : ℕ, H/2 < t - ((j:ℝ)*H+(3*H)*k) ∧ t - ((j:ℝ)*H+(3*H)*k) < 2*H := by
  by_cases hs : j=0 ∧ t<H
  · exact Or.inl hs
  · right
    have hz : (if j=0 then max 0 (H-t) else 0) = 0 := by
      split_ifs with hj
      · exact max_eq_left (by by_contra! hh; exact hs ⟨hj,by linarith⟩)
      · rfl
    rw [rawBlend,hz,add_zero,lt_max_iff] at h
    have hd : infDist t (centers (3*H) ((j:ℝ)*H+5*H/4)) < 3*H/4 := by rcases h with h|h <;> linarith
    by_contra! hn
    apply hd.not_ge
    apply (le_infDist (range_nonempty _)).mpr
    rintro _ ⟨k,rfl⟩
    rw [Real.dist_eq]
    by_cases hh : H/2 < t - ((j:ℝ)*H+(3*H)*k)
    · exact (by linarith [hn k hh] : 3*H/4 ≤ t-((j:ℝ)*H+5*H/4+(3*H)*k)).trans (le_abs_self _)
    · exact (by linarith : 3*H/4 ≤ -(t-((j:ℝ)*H+5*H/4+(3*H)*k))).trans (neg_le_abs _)

end PredictiveMemory.Upper
