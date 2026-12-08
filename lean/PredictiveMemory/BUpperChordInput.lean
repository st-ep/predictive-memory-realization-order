import PredictiveMemory.BUpperChordCell
import PredictiveMemory.BUpperChord

/-! Matching the affine complex waveform to concatenations of actual pasts
and a single admissible future. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

def chordRaw (a b : RawInput 1) (q : unitInterval) : RawInput 1 := by
  let y (s : ℝ) := (1-q.val) • (a.val s).val + q.val • (b.val s).val
  have hy (t : ℝ) : y t ∈ cube 1 := by
    intro i
    change |(1-q.val)*(a.val t).val i+q.val*(b.val t).val i| ≤ 1
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr q.property.2),abs_of_nonneg q.property.1]
    nlinarith only [mul_le_mul_of_nonneg_left ((a.val t).property i) (sub_nonneg.mpr q.property.2),
      mul_le_mul_of_nonneg_left ((b.val t).property i) q.property.1]
  exact ⟨fun t => ⟨y t,hy t⟩,((measurable_const.smul (measurable_subtype_coe.comp a.property)).add
    (measurable_const.smul (measurable_subtype_coe.comp b.property))).subtype_mk⟩

theorem chordSignal_real (a b : RawInput 1) (q : unitInterval) (s : ℝ) :
    chordSignal a b q.val s = (((chordRaw a b q).val s).val 0 : ℂ) := by
  simp [chordSignal,chordRaw]; ring

theorem chordRaw_past {T : ℝ≥0} (a b : Past 1 T) (q : unitInterval) :
    pastOf T (chordRaw (pastRep a) (pastRep b) q) = chordPast a b q := rfl

/-- Using the two cut-and-continue waveforms as endpoints of a single
full-horizon chord recovers the actual real experiment for every chord
parameter, up to a.e. equality in the existing `Input` quotient. -/
theorem concat_chordRaw {T : ℝ≥0} (a b : Past 1 T) (v : Input 1) (q : unitInterval) :
    inputOf (chordRaw (concatRaw T a v) (concatRaw T b v) q) = concat T (chordPast a b q) v := by
  have h : (pastRep (chordPast a b q)).val =ᵐ[volume.restrict (Icc 0 (T:ℝ))]
      (chordRaw (pastRep a) (pastRep b) q).val := Quotient.mk_out (s:=inputSetoid 1 _) _
  rw [Filter.EventuallyEq,ae_restrict_iff' measurableSet_Icc] at h
  apply Quotient.sound
  change (chordRaw _ _ _).val =ᵐ[volume.restrict (Ici 0)] (concatRaw T (chordPast a b q) v).val
  rw [Filter.EventuallyEq,ae_restrict_iff' measurableSet_Ici]
  filter_upwards [h] with s hs h0
  by_cases ht : s < (T:ℝ)
  · simpa [chordRaw,concatRaw,Set.piecewise,ht] using (hs ⟨h0,ht.le⟩).symm
  · apply Subtype.ext
    ext i
    simp [chordRaw,concatRaw,Set.piecewise,ht]
    ring

theorem chordDriver_decompose {n : ℕ} (U : NormalizedUnit n 1) (a b : RawInput 1)
    (q : unitInterval) (p : ℂ) (s : ℝ) (z : Upper.CState n) :
    chordDriver U a b p s z = complexField U ((chordRaw a b q).val s) z +
      ((p-q.val) * (((b.val s).val 0 : ℂ) - ((a.val s).val 0 : ℂ))) • chordRow U 1 z := by
  ext i
  simp [chordDriver,complexField,chordRow,chordSignal,chordRaw]
  ring

/-- Radius and forcing bound for the derivative of squared deviation from
an actual real input chord. The bound is uniform in both raw waveforms. -/
theorem chord_driver_deviation (n : ℕ) : ∃ R : ℝ, 0 < R ∧
    ∀ (U : NormalizedUnit n 1) (a b : RawInput 1) (q : unitInterval) (p : ℂ) (s : ℝ)
      (x : Control n) (z : Upper.CState n), dist z (Upper.complexify x.val) < R →
      let w := z - Upper.complexify x.val
      2*realPair w (chordDriver U a b p s z - Upper.complexify (U.field x.val ((chordRaw a b q).val s))) ≤
        -squaredDeviation w/3 + 3*(80*(n:ℝ)*‖p-(q.val:ℂ)‖)^2 := by
  obtain ⟨R,hR,h⟩ := chord_velocity_bound n
  refine ⟨R,hR,fun U a b q p s x z hz => ?_⟩
  let w := z - Upper.complexify x.val
  let d := (p-q.val)*(((b.val s).val 0:ℂ)-((a.val s).val 0:ℂ))
  have he : Upper.complexify x.val + w = z := by dsimp [w]; abel
  have hn (u : RawInput 1) : ‖((u.val s).val 0 : ℂ)‖ ≤ 1 := by simpa using (u.val s).property 0
  have hsub := (norm_sub_le ((b.val s).val 0:ℂ) ((a.val s).val 0:ℂ)).trans (add_le_add (hn b) (hn a))
  have hnorm : ‖d‖ ≤ 2*‖p-(q.val:ℂ)‖ := by
    rw [norm_mul,mul_comm 2]; gcongr; linarith
  have hs := h U ((chordRaw a b q).val s) x w d (by simpa only [w,←dist_eq_norm] using hz)
  dsimp only at hs ⊢
  rw [he] at hs
  rw [chordDriver_decompose U a b q]
  apply hs.trans
  have hmul : 40*(n:ℝ)*‖d‖ ≤ 80*(n:ℝ)*‖p-(q.val:ℂ)‖ := by
    calc 40*(n:ℝ)*‖d‖ ≤ 40*(n:ℝ)*(2*‖p-(q.val:ℂ)‖) := mul_le_mul_of_nonneg_left hnorm (by positivity)
         _ = _ := by ring
  have hsquare := pow_le_pow_left₀ (show 0 ≤ 40*(n:ℝ)*‖d‖ by positivity) hmul 2
  linarith only [hsquare]

theorem chordRaw_same (u : RawInput 1) : chordRaw u u 0 = u := by
  apply Subtype.ext
  funext t
  apply Subtype.ext
  simp [chordRaw]

theorem chordDriver_same {n : ℕ} (U : NormalizedUnit n 1) (u : RawInput 1) (p : ℂ) (s : ℝ) :
    chordDriver U u u p s = chordDriver U u u 0 s := by
  funext z
  simp [chordDriver,chordSignal]

end PredictiveMemory.Cubic
