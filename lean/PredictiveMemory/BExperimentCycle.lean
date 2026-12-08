import PredictiveMemory.CubicAddress
import PredictiveMemory.BExperimentBanks

/-! Inverse realization of prepared address paths by the actual two physical
filters. The prescribed acceleration may jump, including at cycle boundaries. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped NNReal Topology
namespace PredictiveMemory.CubicExperiment

/-- A prescribed displacement, its ordinary speed (twice the manuscript's
velocity), and its measurable acceleration. All three refer to physical time. -/
structure PreparedPath where
  displacement : ℝ → ℝ
  speed : ℝ → ℝ
  acceleration : ℝ → ℝ
  measurable_acceleration : Measurable acceleration
  displacement_ac : ∀ a b, AbsolutelyContinuousOnInterval displacement a b
  speed_ac : ∀ a b, AbsolutelyContinuousOnInterval speed a b
  displacement_deriv : ∀ᵐ t, HasDerivAt displacement (speed t) t
  speed_deriv : ∀ᵐ t, HasDerivAt speed (acceleration t) t

namespace PreparedPath

def drive (p : PreparedPath) (t : ℝ) : ℝ :=
  p.acceleration t + 3*p.speed t + 2*p.displacement t

private theorem cont_of_ac {f : ℝ → ℝ} (h : ∀ a b, AbsolutelyContinuousOnInterval f a b) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply ((h (t-1) (t+1)).uniformContinuousOn.continuousOn.continuousAt ?_)
  rw [uIcc_of_le (by linarith : t-1 ≤ t+1)]
  exact Icc_mem_nhds (by linarith) (by linarith)

theorem drive_measurable (p : PreparedPath) : Measurable p.drive :=
  (p.measurable_acceleration.add (measurable_const.mul (cont_of_ac p.speed_ac).measurable)).add
    (measurable_const.mul (cont_of_ac p.displacement_ac).measurable)

/-- The clamp only defines unused times outside a bounded, executed segment. -/
def segment (p : PreparedPath) (T : ℝ≥0) : Replay.Segment where
  duration := T
  value t := max (-1) (min 1 (p.drive t))
  measurable_value := measurable_const.max (measurable_const.min p.drive_measurable)
  bounded_value t := abs_le.mpr ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩

private theorem response_from_path {l : ℝ} {f X : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hX : AbsolutelyContinuousOnInterval X 0 t) (hi : X 0 = 0)
    (hd : ∀ᵐ q, q ∈ Icc 0 t → HasDerivAt X (-l*X q + f q) q) :
    Bilinear.response l 0 f t = X t := by
  obtain ⟨K,hK⟩ := (show ContDiff ℝ 1 (fun s : ℝ => exp (l*s)) by fun_prop).contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_Icc (min 0 t) (max 0 t)) isCompact_Icc
  let Y := fun s => exp (l*s)*X s
  have hY : AbsolutelyContinuousOnInterval Y 0 t := hK.absolutelyContinuousOnInterval.fun_mul hX
  have hI : (∫ q in (0:ℝ)..t, exp (l*q)*f q) = Y t-Y 0 := by
    rw [← hY.integral_deriv_eq_sub]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hd] with q hq hmem
    rw [uIoc_of_le ht] at hmem
    have he := (((hasDerivAt_id q).const_mul l).exp.mul (hq ⟨hmem.1.le,hmem.2⟩)).deriv
    change _ = deriv Y q
    change deriv Y q = _ at he
    rw [he]
    dsimp
    ring
  unfold Bilinear.response
  rw [hI]
  simp only [Y,hi,mul_zero,exp_zero,sub_zero,zero_add]
  rw [← mul_assoc, ← exp_add]
  ring_nf
  simp

/-- A measurable input executing the prescribed drive through the observation
has exactly the prescribed physical position and velocity. -/
theorem realizes (p : PreparedPath) (u : Input 1) {t : ℝ} (ht : 0 ≤ t)
    (h₀ : p.displacement 0 = 0) (hv₀ : p.speed 0 = 0)
    (hu : ∀ᵐ q, q ∈ Icc 0 t → Bilinear.signal u q = p.drive q) :
    position u t = p.displacement t ∧ velocity u t = p.speed t/2 := by
  let X := fun q => p.displacement q + (1/2:ℝ)*p.speed q
  let Z := fun q => p.displacement q + p.speed q
  have x : firstAddress u t = X t := by
    apply response_from_path ht ((p.displacement_ac 0 t).fun_add ((p.speed_ac 0 t).const_mul (1/2:ℝ)))
      (by simp [h₀,hv₀])
    filter_upwards [p.displacement_deriv,p.speed_deriv,hu] with q hs hv he hq
    rw [he hq]
    convert hs.add (hv.const_mul (1/2:ℝ)) using 1
    unfold drive; ring
  have z : secondAddress u t = Z t := by
    apply response_from_path ht ((p.displacement_ac 0 t).fun_add (p.speed_ac 0 t))
      (by simp [h₀,hv₀])
    filter_upwards [p.displacement_deriv,p.speed_deriv,hu] with q hs hv he hq
    rw [he hq]
    convert hs.add hv using 1
    unfold drive; ring
  unfold position velocity
  rw [x,z]; dsimp [X,Z]
  constructor <;> ring

/-- A single genuinely admissible time segment realizes its displacement at
every observation up to and including its last instant. -/
theorem segment_realizes (p : PreparedPath) (T : ℝ≥0)
    (h₀ : p.displacement 0 = 0) (hv₀ : p.speed 0 = 0)
    (hb : ∀ t ∈ Icc (0:ℝ) T, |p.drive t| ≤ 1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    position (Replay.programInput [p.segment T]) t = p.displacement t ∧
      velocity (Replay.programInput [p.segment T]) t = p.speed t/2 := by
  apply p.realizes _ ht.1 h₀ hv₀
  let raw := Replay.programRaw [p.segment T]
  have hrep : (inputRep (inputOf raw)).val =ᵐ[volume.restrict (Ici 0)] raw.val :=
    Quotient.exact (Quotient.out_eq (inputOf raw))
  filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp hrep,volume.ae_ne (T:ℝ)] with q he hne hq
  change ((inputRep (inputOf raw)).val q).val 0 = p.drive q
  rw [he hq.1]
  change (if q < (T:ℝ) then max (-1) (min 1 (p.drive q)) else 0) = p.drive q
  have hm := abs_le.mp (hb q ⟨hq.1,hq.2.trans ht.2⟩)
  rw [if_pos (lt_of_le_of_ne (hq.2.trans ht.2) hne),min_eq_right hm.2,max_eq_right hm.1]

end PreparedPath
end PredictiveMemory.CubicExperiment
