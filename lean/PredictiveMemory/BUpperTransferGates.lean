import PredictiveMemory.UpperCycle

/-! Normalized periodic sampling and copy strips. A clock gate has exactly
unit mass on every repeat, with a free strip width and a moving centre. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

theorem nearest_cycle_center {p c t : ℝ} (hp : 0 < p) (k : ℕ)
    (hnear : |t-(c+p*k)| ≤ p/2) : infDist t (Upper.centers p c) = |t-(c+p*k)| := by
  have hmem : c+p*k ∈ Upper.centers p c := ⟨k,rfl⟩
  apply le_antisymm (infDist_le_dist_of_mem hmem)
  apply (le_infDist (range_nonempty _)).mpr
  rintro x ⟨j,rfl⟩
  rw [Real.dist_eq]
  rcases lt_trichotomy j k with h|rfl|h
  · have hi : (j:ℝ)+1 ≤ k := by exact_mod_cast h
    have hpos := mul_le_mul_of_nonneg_left hi hp.le
    rw [abs_le] at hnear
    apply (abs_le.mpr ⟨by linarith only [hnear.1,hpos],by linarith only [hpos,hp]⟩ : |t-(c+p*k)| ≤ t-(c+p*j) ).trans (le_abs_self _)
  · exact le_rfl
  · have hi : (k:ℝ)+1 ≤ j := by exact_mod_cast h
    have hpos := mul_le_mul_of_nonneg_left hi hp.le
    rw [abs_le] at hnear
    apply (abs_le.mpr ⟨by linarith only [hpos,hp],by linarith only [hnear.2,hpos]⟩ : |t-(c+p*k)| ≤ -(t-(c+p*j))).trans (neg_le_abs _)

def stripShape (r t : ℝ) : ℝ := max 0 (min 1 ((r-|t|)/(r/2)))

def stripMass (r : ℝ) : ℝ := ∫ t in -r..r, stripShape r t

theorem stripShape_continuous (r : ℝ) : Continuous (stripShape r) := by unfold stripShape; fun_prop

theorem stripMass_pos {r : ℝ} (hr : 0 < r) : 0 < stripMass r := by
  have hi : IntervalIntegrable (stripShape r) volume (-r) r := (stripShape_continuous r).intervalIntegrable (-r) r
  have hmid : (∫ t in -(r/2)..(r/2), stripShape r t) = r := by
    rw [intervalIntegral.integral_congr (g:=fun _ => (1:ℝ)) (by
      rw [uIcc_of_le (by linarith)]
      intro s hs
      have habs : |s| ≤ r/2 := abs_le.mpr hs
      have ht : 1 ≤ (r-|s|)/(r/2) := (one_le_div (half_pos hr)).mpr (by linarith)
      simp [stripShape,min_eq_left ht])]
    simp
  apply hr.trans_le
  calc
    r = ∫ t in -(r/2)..(r/2), stripShape r t := hmid.symm
    _ ≤ stripMass r := ?_
  exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    (.of_forall fun t => (le_max_left 0 _ : 0 ≤ stripShape r t)) hi

def unitStrip (period center radius t : ℝ) : ℝ := Upper.gateTrain period center radius (radius/2) t / stripMass radius

theorem unitStrip_regular (p c r : ℝ) : LocallyLipschitz (unitStrip p c r) :=
  (show ContDiff ℝ 1 (fun y : ℝ => y/stripMass r) by fun_prop).locallyLipschitz.comp (Upper.gateTrain_regular p c r (r/2))

theorem unitStrip_nonneg {r : ℝ} (hr : 0 < r) (p c t : ℝ) : 0 ≤ unitStrip p c r t :=
  div_nonneg (Upper.gateTrain_bounds ..).1 (stripMass_pos hr).le

theorem unitStrip_zero {p c r t : ℝ} (hr : 0 < r) (h : ∀ k : ℕ, r ≤ |t-(c+p*k)|) : unitStrip p c r t = 0 := by
  unfold unitStrip
  rw [Upper.gateTrain_zero (half_pos hr) h,zero_div]

theorem unitStrip_mass {p c r : ℝ} (hp : 0 < p) (hr : 0 < r) (hfit : r ≤ p/2) (k : ℕ) :
    (∫ s in ((c+p*k)-r)..((c+p*k)+r), unitStrip p c r s) = 1 := by
  let C := c+p*k
  have e : (∫ s in (C-r)..(C+r), Upper.gateTrain p c r (r/2) s) = stripMass r := by
    rw [intervalIntegral.integral_congr (g:=fun s => stripShape r (s-C)) (by
      rw [uIcc_of_le (by linarith)]
      intro s hs
      have hn : |s-C| ≤ r := abs_le.mpr ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
      unfold Upper.gateTrain stripShape
      rw [nearest_cycle_center hp k (hn.trans hfit)])]
    have ht := intervalIntegral.integral_comp_add_right (stripShape r) (-C) (a:=C-r) (b:=C+r)
    rw [show C-r + -C = -r by ring,show C+r + -C = r by ring] at ht
    exact ht
  change (∫ s in (C-r)..(C+r), Upper.gateTrain p c r (r/2) s / stripMass r) = 1
  rw [intervalIntegral.integral_div,e,div_self (stripMass_pos hr).ne']

end PredictiveMemory.Cubic
