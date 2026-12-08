import PredictiveMemory.BPhysicalRealMasks
import PredictiveMemory.BPhysicalReturnModulations
import PredictiveMemory.CubicAddress

/-! The real Fourier modes of the return detector as entire functions, both
of the physical address coordinates and of the centered physical filters. -/
noncomputable section
open Real Set Finset
namespace PredictiveMemory.BPhysical.MaskSpectrum
open CubicExperiment

def complexAngle (k : ℤ×ℤ) (s v : ℂ) : ℂ :=
  ((2*π/8:ℝ):ℂ)*((k.1:ℂ)*(s+4)+(k.2:ℂ)*(v+4))

def complexWave (m : Mode) (s v : ℂ) : ℂ :=
  if m.2 then Complex.sin (complexAngle m.1 s v) else Complex.cos (complexAngle m.1 s v)

theorem complex_eq (m : Mode) (s v : ℝ) : complexWave m s v = (scalarWave m s v:ℂ) := by
  have h : complexAngle m.1 s v = (angle m.1 s v:ℂ) := by
    unfold complexAngle angle coord
    push_cast; ring
  unfold complexWave scalarWave
  rw [h]
  split <;> simp

private theorem trig_norm (b : Bool) (z : ℂ) :
    ‖if b then Complex.sin z else Complex.cos z‖ ≤ exp ‖z‖ := by
  have h₁ : ‖Complex.exp (z*Complex.I)‖ ≤ exp ‖z‖ := by simpa using Complex.norm_exp_le_exp_norm (z*Complex.I)
  have h₂ : ‖Complex.exp (-z*Complex.I)‖ ≤ exp ‖z‖ := by simpa using Complex.norm_exp_le_exp_norm (-z*Complex.I)
  cases b
  · change ‖Complex.cos z‖ ≤ _
    rw [Complex.cos,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact (norm_add_le ..).trans (by linarith)
  · change ‖Complex.sin z‖ ≤ _
    rw [Complex.sin,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact (norm_sub_le ..).trans (by linarith)

def frequencyCost (H : ℝ) := (2*π/8)*(H+4)

theorem complex_bound (m : Mode) {s v : ℂ} {H : ℝ} (hs : ‖s‖ ≤ H) (hv : ‖v‖ ≤ H) :
    ‖complexWave m s v‖ ≤ exp (frequencyCost H*(frequency m:ℝ)) := by
  apply (trig_norm _ _).trans
  apply exp_le_exp.mpr
  have k (i : ℤ) : ‖(i:ℂ)‖ = (i.natAbs:ℝ) := by
    rw [Complex.norm_intCast]; cases i with
    | ofNat n => simp
    | negSucc n => simp [abs_of_nonpos (show -1 + -(n:ℝ) ≤ 0 by linarith [Nat.cast_nonneg n (α:=ℝ)])]
  have b (z : ℂ) (hz : ‖z‖ ≤ H) : ‖z+4‖ ≤ H+4 := by
    apply (norm_add_le ..).trans; simpa using add_le_add_right hz 4
  have hi : 0 ≤ 2*π/8 := by positivity
  unfold complexAngle
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hi]
  change _ ≤ frequencyCost H * ((m.1.1.natAbs+m.1.2.natAbs:ℕ):ℝ)
  rw [Nat.cast_add,frequencyCost,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hi
  apply (norm_add_le ..).trans
  simp only [norm_mul,k]
  have h₁ := mul_le_mul_of_nonneg_left (b s hs) (Nat.cast_nonneg m.1.1.natAbs)
  have h₂ := mul_le_mul_of_nonneg_left (b v hv) (Nat.cast_nonneg m.1.2.natAbs)
  linarith only [h₁,h₂]

theorem holo_wave {n : ℕ} {U : Set (Fin n → ℂ)} {s v : (Fin n → ℂ) → ℂ}
    (hs : DifferentiableOn ℂ s U) (hv : DifferentiableOn ℂ v U) (m : Mode) :
    DifferentiableOn ℂ (fun z => complexWave m (s z) (v z)) U := by
  unfold complexWave complexAngle
  split <;> fun_prop

theorem holo_param {U : Set ℂ} {s v : ℂ → ℂ}
    (hs : DifferentiableOn ℂ s U) (hv : DifferentiableOn ℂ v U) (m : Mode) :
    DifferentiableOn ℂ (fun z => complexWave m (s z) (v z)) U := by
  unfold complexWave complexAngle
  split <;> fun_prop

def affineWave {n : ℕ} {H : ℝ} (s v : TubeFunction n H) (m : Mode) :
    TubeFunction n (exp (frequencyCost H*(frequency m:ℝ))) where
  val z := scalarWave m (s.val z) (v.val z)
  ext z := complexWave m (s.ext z) (v.ext z)
  holo := holo_wave s.holo v.holo m
  bound z hz := complex_bound m (s.bound z hz) (v.bound z hz)
  real_eq z hz := by rw [s.real_eq z hz,v.real_eq z hz,complex_eq]

private def neg {n : ℕ} {H : ℝ} (s : TubeFunction n H) : TubeFunction n H where
  val z := -s.val z
  ext z := -s.ext z
  holo := s.holo.neg
  bound z hz := (norm_neg _).le.trans (s.bound z hz)
  real_eq z hz := by simp [s.real_eq z hz]

def addressS : TubeFunction 2 6 :=
  (((TubeFunction.coord (0:Fin 2)).add (TubeFunction.coord 0)).add (neg (TubeFunction.coord 1))).widen (by norm_num)
def addressV : TubeFunction 2 6 :=
  ((TubeFunction.coord (1:Fin 2)).add (neg (TubeFunction.coord 0))).widen (by norm_num)

def addressWave (m : Mode) := affineWave addressS addressV m

theorem addressWave_val (m : Mode) (u : Input 1) (q : ℝ) :
    (addressWave m).val (addresses u q) = scalarWave m (position u q) (velocity u q) := by
  apply congrArg₂ (scalarWave m)
  · change firstAddress u q+firstAddress u q + -secondAddress u q = 2*firstAddress u q-secondAddress u q
    ring
  · rfl

private def scalarOffset {n : ℕ} (v : ℝ) (h : |v| ≤ 1) : TubeFunction n 1 where
  val _ := v
  ext _ := v
  holo := differentiableOn_const _
  bound _ _ := by simpa [Real.norm_eq_abs] using h
  real_eq _ _ := rfl

def centeredWave (p : ℕ) (x : ℝ) (m : Mode) : TubeFunction 4 (exp (frequencyCost 6*(frequency m:ℝ))) :=
  let χ₀ := (RootDetector.build p x).χ 0
  let b := (RootDetector.build p x).χbox 0
  let s : TubeFunction 4 6 := ((scalarOffset χ₀ (by rw [abs_of_nonneg b.1]; exact b.2)).add (TubeFunction.coord 2)).widen (by norm_num)
  let v : TubeFunction 4 6 := (TubeFunction.coord 3).widen (by norm_num)
  affineWave s v m

theorem centeredWave_val (p : ℕ) (x : ℝ) (m : Mode) (q : State 4) :
    (centeredWave p x m).val q = scalarWave m ((RootDetector.build p x).χ 0 + q 2) (q 3) := rfl

end PredictiveMemory.BPhysical.MaskSpectrum
