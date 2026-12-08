import PredictiveMemory.BPhysicalSeriesFamily
import PredictiveMemory.BPhysicalWaveTube

/-! Finite sums, finite products and entire trigonometric functions on the
weighted coefficient families. Bounds depend on total frequency, uniformly
in the age of the two filters. -/
noncomputable section
open Real Finset
namespace PredictiveMemory.BPhysical.WeightedSeries.Family
open MaskSpectrum

variable {c β : ℝ}

def finiteSum {J : Type*} (s : Finset J) (f : J → ℝ → ℝ → ℂ) (U : J → ℝ)
    (hc : 0 ≤ c) (hβ : 0 < β) (F : ∀ i, Family c β (U i) (f i)) :
    Family c β (∑ i ∈ s,U i) (fun t z => ∑ i ∈ s, f i t z) := by
  classical
  apply Classical.choice
  induction s using Finset.induction_on with
  | empty => simp; exact ⟨constant hβ _ measurable_const (by simp)⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact ⟨add hc (F i) ih.some⟩

def finiteProduct {J : Type*} (s : Finset J) (f : J → ℝ → ℝ → ℂ) (U : J → ℝ)
    (hc : 0 ≤ c) (hβ : 0 < β) (hβ' : β ≤ 1) (F : ∀ i, Family c β (U i) (f i)) :
    Family c β (∏ i ∈ s,U i) (fun t z => ∏ i ∈ s, f i t z) := by
  classical
  apply Classical.choice
  induction s using Finset.induction_on with
  | empty => simp; exact ⟨constant hβ _ measurable_const (by simp)⟩
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact ⟨mul hc hβ.le hβ' (F i) ih.some⟩

private def plusConst {U : ℝ} {f : ℝ → ℝ → ℂ} (hc : 0 ≤ c) (hβ : 0 < β) (F : Family c β U f) (d : ℂ) :
    Family c β (U+‖d‖) (fun t z => f t z+d) := add hc F (constant hβ _ measurable_const (fun _ => le_rfl))

def angleFamily {H : ℝ} {s v : ℝ → ℝ → ℂ} (hc : 0 ≤ c) (hβ : 0 < β)
    (S : Family c β H s) (V : Family c β H v) (m : MaskSpectrum.Mode) :
    Family c β (frequencyCost H*(frequency m:ℝ)) (fun t z => complexAngle m.1 (s t z) (v t z)) := by
  let A := (plusConst hc hβ S 4).scale (m.1.1:ℂ)
  let B := (plusConst hc hβ V 4).scale (m.1.2:ℂ)
  let F := (add hc A B).scale (2*π/8:ℝ)
  apply F.weaken
  have normz (i : ℤ) : ‖(i:ℂ)‖=(i.natAbs:ℝ) := by
    rw [Complex.norm_intCast]; cases i with
    | ofNat n => simp
    | negSucc n => simp [abs_of_nonpos (show -1 + -(n:ℝ) ≤ 0 by linarith [Nat.cast_nonneg n (α:=ℝ)])]
  simp only [normz,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 2*π/8)]
  simp only [frequencyCost,frequency,Gevrey.totalFreq,Nat.cast_add]; ring_nf; rfl

def trig {H : ℝ} {f : ℝ → ℝ → ℂ} (hc : 0 ≤ c) (hβ : 0 < β) (hβ' : β ≤ 1)
    (F : Family c β H f) (b : Bool) :
    Family c β (exp H) (fun t z => if b then Complex.sin (f t z) else Complex.cos (f t z)) := by
  let A := exponential hc hβ hβ' (F.scale Complex.I)
  let B := exponential hc hβ hβ' (F.scale (-Complex.I))
  have hI := Complex.norm_I
  have half : ‖(1/2:ℂ)‖ = 1/2 := by norm_num
  have hhalf : ‖(Complex.I/2)‖ = 1/2 := by norm_num
  have hm : ‖(-Complex.I/2)‖ = 1/2 := by norm_num
  cases b
  · let C := (add hc (A.scale (1/2)) (B.scale (1/2))).weaken
      (show ‖(1/2:ℂ)‖*exp (‖Complex.I‖*H)+‖(1/2:ℂ)‖*exp (‖-Complex.I‖*H) ≤ exp H by rw [half,hI,norm_neg,hI,one_mul]; linarith)
    apply C.congr
    intro t z
    simp only [Bool.false_eq_true,if_false,Complex.cos]
    rw [mul_comm Complex.I,show -Complex.I*f t z= -(f t z)*Complex.I by ring]
    ring
  · let C := (add hc (B.scale (Complex.I/2)) (A.scale (-Complex.I/2))).weaken
      (show ‖Complex.I/2‖*exp (‖-Complex.I‖*H)+‖-Complex.I/2‖*exp (‖Complex.I‖*H) ≤ exp H by
        rw [hhalf,hm,norm_neg,hI,one_mul]; linarith)
    apply C.congr
    intro t z
    simp only [if_true,Complex.sin]
    rw [mul_comm Complex.I,show -Complex.I*f t z= -(f t z)*Complex.I by ring]
    ring

def waveFamily {H : ℝ} {s v : ℝ → ℝ → ℂ} (hc : 0 ≤ c) (hβ : 0 < β) (hβ' : β ≤ 1)
    (S : Family c β H s) (V : Family c β H v) (m : Mode) :
    Family c β (exp (frequencyCost H*(frequency m:ℝ))) (fun t z => complexWave m (s t z) (v t z)) :=
  trig hc hβ hβ' (angleFamily hc hβ S V m) m.2

end PredictiveMemory.BPhysical.WeightedSeries.Family
