import PredictiveMemory.BPhysicalTruncatedMoments
import PredictiveMemory.BPhysicalFilterSampling

/-! The Fourier masks are evaluated on the genuine address and the original
two filters. These identities include both initial filter values at startup. -/
noncomputable section
open Set Real MeasureTheory Finset
namespace PredictiveMemory.BPhysical.DetectorSignals
open MaskSpectrum CubicExperiment RootDetector ReturnGeometry ModeProducts

def data (p : ℕ) (x : ℝ) (u : Input 1) (filtered : Bool) (t : ℝ) : ℝ×ℝ :=
  if filtered then (mass u (build p x).χ rate t, weighted u (build p x).χ rate t)
  else (position u t,velocity u t)

def kind (filtered : Bool) : Kind := if filtered then .phase else .marker

def trueAtom (p : ℕ) (x : ℝ) (u : Input 1) (filtered : Bool) (t : ℝ) : ℝ :=
  atom p x (kind filtered) (data p x u filtered t).1 (data p x u filtered t).2

def trueWave (p : ℕ) (x : ℝ) (u : Input 1) (filtered : Bool) (m : Mode) (t : ℝ) : ℝ :=
  scalarWave m (data p x u filtered t).1 (data p x u filtered t).2

private theorem s_cont (u : Input 1) : Continuous (position u) :=
  continuous_iff_continuousAt.mpr fun t => (position_hasDerivAt u t).continuousAt

private theorem responseContinuous (l y : ℝ) {g : ℝ → ℝ} (hg : Continuous g) : Continuous (Bilinear.response l y g) := by
  unfold Bilinear.response
  exact (by fun_prop : Continuous (fun t : ℝ => exp (-l*t))).mul (continuous_const.add
    (intervalIntegral.continuous_primitive (fun _ _ => (by fun_prop : Continuous (fun q : ℝ => exp (l*q)*g q)).intervalIntegrable ..) 0))

theorem data_cont (p : ℕ) (x : ℝ) (u : Input 1) (f : Bool) : Continuous (data p x u f) := by
  have hs := s_cont u
  have hv := velocity_continuous u
  have hχ := (build p x).χcont.comp hs
  cases f
  · exact hs.prodMk hv
  · exact (responseContinuous _ _ (by fun_prop)).prodMk (responseContinuous _ _ (by fun_prop))

private theorem XY (p : ℕ) (x : ℝ) (u : Input 1) {t : ℝ} (ht : 0 ≤ t) :
    |mass u (build p x).χ rate t| ≤ 1 ∧ |weighted u (build p x).χ rate t| ≤ 1 := by
  let D := build p x
  have hs := s_cont u
  have hv := velocity_continuous u
  have hχ := D.χcont
  have box (q : ℝ) : |D.χ q| ≤ 1 := by rw [abs_of_nonneg (D.χbox q).1]; exact (D.χbox q).2
  have rp := rate_pos
  constructor
  · apply Bilinear.response_bound ht (box 0) ((by fun_prop : Continuous (fun q : ℝ => rate*D.χ (position u q))).intervalIntegrable ..)
    intro q _
    rw [abs_mul,abs_of_pos rp]; exact mul_le_mul_of_nonneg_left (box _) rp.le
  · apply Bilinear.response_bound ht (by norm_num : |(0:ℝ)| ≤ 1)
      ((by fun_prop : Continuous (fun q : ℝ => rate*D.χ (position u q)*velocity u q)).intervalIntegrable ..)
    intro q hq
    obtain ⟨ba,bb⟩ := address_bounds u hq.1
    have vb : |velocity u q| ≤ 1 := (abs_sub ..).trans (by linarith only [ba,bb])
    rw [abs_mul,abs_mul,abs_of_pos rp]
    calc
      _ ≤ (rate*1)*1 := mul_le_mul (mul_le_mul_of_nonneg_left (box _) rp.le) vb (abs_nonneg _) (by positivity)
      _ = _ := by ring

theorem data_box (p : ℕ) (x : ℝ) (u : Input 1) (f : Bool) {t : ℝ} (ht : 0 ≤ t) :
    (data p x u f t).1 ∈ Set.Icc (-2:ℝ) 2 ∧ (data p x u f t).2 ∈ Set.Icc (-2:ℝ) 2 := by
  have h2 {z : ℝ} (hz : |z| ≤ 2) : z ∈ Set.Icc (-2:ℝ) 2 := abs_le.mp hz
  cases f
  · obtain ⟨ba,bb⟩ := address_bounds u ht
    have hp := abs_sub (2*firstAddress u t) (secondAddress u t)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hp
    exact ⟨h2 (hp.trans (by linarith)),h2 ((abs_sub ..).trans (by linarith only [ba,bb]))⟩
  · have ⟨m,v⟩ := XY p x u ht
    exact ⟨h2 (m.trans (by norm_num)),h2 (v.trans (by norm_num))⟩

theorem trueAtom_cont (p : ℕ) (x : ℝ) (u : Input 1) (f : Bool) : Continuous (trueAtom p x u f) := by
  let Y := data p x u f
  have h₁ : Continuous (fun t => (Y t).1) := (data_cont p x u f).fst
  have h₂ : Continuous (fun t => (Y t).2) := (data_cont p x u f).snd
  have hs := (Gevrey.step_smooth p).continuous
  have hb := (Gevrey.bump_smooth p).continuous
  have hd := (build p x).safe_cont
  have hz (t : ℝ) : smoothSafe p (Y t).1 ≠ 0 := ((build p x).safe_pos _).ne'
  change Continuous (fun t => atom p x (kind f) (Y t).1 (Y t).2)
  cases e : kind f <;> dsimp [atom,velocityGate,density,build] <;> fun_prop (disch := first | exact hz _ | exact hz)

theorem trueWave_cont (p : ℕ) (x : ℝ) (u : Input 1) (f : Bool) (m : Mode) :
    Continuous (trueWave p x u f m) := by
  have h₁ := (data_cont p x u f).fst
  have h₂ := (data_cont p x u f).snd
  unfold trueWave scalarWave angle coord
  split <;> fun_prop

theorem moment_product (p : ℕ) (x : ℝ) (u : Input 1) (a b : ℝ) (d : ℕ) :
    (build p x).moment u (density p x) (velocityGate p) a b d =
      ∫ t in a..b, ∏ i : Fin (d+1), trueAtom p x u (i.val ≠ 0) t := by
  unfold ReturnGeometry.Detector.moment
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [Fin.prod_univ_succ]
  simp [trueAtom,kind,data,atom,ReturnGeometry.Detector.value,label,build]

def source (p : ℕ) (x : ℝ) (u : Input 1) (idx : Bool) (q : ℝ) : ℝ :=
  atom p x (if idx then .velocity else .mass) (position u q) (velocity u q)

theorem centered (p : ℕ) (x : ℝ) (u : Input 1) (idx : Bool) (t : ℝ) :
    (if idx then (data p x u true t).2 else (data p x u true t).1 : ℝ) =
      source p x u idx 0 + Bilinear.response rate 0 (fun q => rate*(source p x u idx q-source p x u idx 0)) t := by
  have hχ := (build p x).χcont
  have hs := s_cont u
  have hv := velocity_continuous u
  have c : Continuous (fun q : ℝ => (build p x).χ (position u q)) := hχ.comp hs
  cases idx
  · change mass u (build p x).χ rate t = _
    simp only [source,Bool.false_eq_true,if_false,atom,position_zero]
    unfold mass
    rw [Bilinear.response_duhamel,Bilinear.response_duhamel,mul_zero,zero_add]
    have hi : (∫ q in (0:ℝ)..t, exp (-rate*(t-q))*(rate*((build p x).χ (position u q)-(build p x).χ 0))) =
        (∫ q in (0:ℝ)..t, exp (-rate*(t-q))*(rate*(build p x).χ (position u q))) -
        ∫ q in (0:ℝ)..t, exp (-rate*(t-q))*(rate*(build p x).χ 0) := by
      rw [←intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable ..)
        ((by fun_prop : Continuous _).intervalIntegrable ..)]
      apply intervalIntegral.integral_congr; intro q _; ring
    rw [hi]
    have derivative (q : ℝ) : HasDerivAt (fun z : ℝ => exp (-rate*(t-z))*(build p x).χ 0)
        (exp (-rate*(t-q))*(rate*(build p x).χ 0)) q := by
      convert ((((hasDerivAt_const q t).sub (hasDerivAt_id q)).const_mul (-rate)).exp.mul_const _) using 1; dsimp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => derivative q) ((by fun_prop : Continuous _).intervalIntegrable ..)]
    simp; ring
  · simp only [source,ite_true,atom,position_zero,velocity_zero,mul_zero,sub_zero,zero_add]
    change Bilinear.response rate 0 _ t = Bilinear.response rate 0 _ t
    congr 2; funext q; ring

end PredictiveMemory.BPhysical.DetectorSignals
