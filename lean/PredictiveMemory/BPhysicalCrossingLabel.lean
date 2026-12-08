import PredictiveMemory.BPhysicalFrozenFilter

/-! A crossing receives a single real label. The filter denominator has a
uniform lower bound throughout each counted traversal, independently of any
past holds. -/
noncomputable section
open Set Real
namespace PredictiveMemory.BPhysical.ReturnGeometry
open CubicExperiment

def massFloor : ℝ := (exp (-1)-exp (-2))/2

theorem massFloor_pos : 0 < massFloor := by
  unfold massFloor
  exact half_pos (sub_pos.mpr (exp_lt_exp.mpr (by norm_num)))

/-- A single mask with a safe denominator, including small mass during
an arbitrary hold. Its analytic approximation is handled separately. -/
def label (u : Input 1) (χ safe S : ℝ → ℝ) (l t : ℝ) : ℝ :=
  S (weighted u χ l t / safe (mass u χ l t))

structure Detector (L R c : ℝ) where
  rate : ℝ
  rate_pos : 0 < rate
  buffer : ℝ
  fast : 4/rate ≤ c/2
  clear : buffer ≤ c/rate
  quick : rate*((R-L)/(2*c)) ≤ log 2
  accuracy : 2/rate ≤ c*massFloor
  χ : ℝ → ℝ
  χcont : Continuous χ
  χbox : ∀ x, χ x ∈ Icc (0:ℝ) 1
  inactive : ∀ x ∈ Icc L R, χ x = 0
  away : ∀ x, x ≤ L-buffer → χ x = 1
  safe : ℝ → ℝ
  safe_cont : Continuous safe
  safe_pos : ∀ x, 0 < safe x
  safe_eq : ∀ x, massFloor ≤ x → safe x = x
  step : ℝ → ℝ
  step_cont : Continuous step
  step_box : ∀ x, step x ∈ Icc (0:ℝ) 1
  step_zero : ∀ x, x ≤ 6*c → step x = 0
  step_one : ∀ x, 8*c ≤ x → step x = 1

namespace Detector
variable {u : Input 1} {a b L R c : ℝ} (D : Detector L R c)
def value (u : Input 1) := label u D.χ D.safe D.step D.rate

theorem reliable (C : Crossing u a b L R c) (ha : 0 ≤ a) (hc : 0 < c)
    {t : ℝ} (ht : t ∈ Icc C.entry C.exitTime) :
    massFloor ≤ mass u D.χ D.rate t ∧
    |weighted u D.χ D.rate t / safe D (mass u D.χ D.rate t) - velocity u t| ≤ c := by
  have hm := entry_mass C ha hc D.rate_pos D.fast D.clear D.χcont (fun x => (D.χbox x).1) D.away
  have hf := (frozen (l:=D.rate) C hc.le D.χcont D.inactive ht).1
  have hz := mul_le_mul_of_nonneg_left ((sub_le_sub_right ht.2 _).trans (C.duration hc)) D.rate_pos.le
  have hhalf : 1/2 ≤ exp (-D.rate*(t-C.entry)) := by
    have h := exp_le_exp.mpr (show -log 2 ≤ -D.rate*(t-C.entry) by linarith [D.quick])
    rw [exp_neg,exp_log (by norm_num : (0:ℝ)<2)] at h
    simpa [one_div] using h
  have hfloor : massFloor ≤ mass u D.χ D.rate t := by
    rw [hf]
    apply (mul_le_mul hhalf hm (sub_nonneg.mpr (exp_le_exp.mpr (by norm_num))) (exp_pos _).le : _).trans_eq' ?_
    unfold massFloor
    ring
  refine ⟨hfloor,?_⟩
  let A := mass u D.χ D.rate t
  have hA : 0 < A := massFloor_pos.trans_le hfloor
  have htrack := tracking u D.χcont D.χbox D.rate_pos ((ha.trans C.first).trans ht.1)
  rw [D.safe_eq _ hfloor,div_sub',abs_div,abs_of_pos hA,div_le_iff₀ hA]
  · exact htrack.trans (D.accuracy.trans (mul_le_mul_of_nonneg_left hfloor hc.le))
  · exact hA.ne'

theorem constantOn (C : Crossing u a b L R c) (ha : 0 ≤ a) (hc : 0 < c)
    {t : ℝ} (ht : t ∈ Icc C.entry C.exitTime) : D.value u t = D.value u C.entry := by
  have h₀ := (D.reliable C ha hc (left_mem_Icc.mpr C.ordered.le)).1
  have h₁ := (D.reliable C ha hc ht).1
  obtain ⟨hA,hW⟩ := frozen (l:=D.rate) C hc.le D.χcont D.inactive ht
  unfold value label
  rw [D.safe_eq _ h₀,D.safe_eq _ h₁,hA,hW,mul_div_mul_left _ _ (exp_pos _).ne']

theorem positive_speed (C : Crossing u a b L R c) (ha : 0 ≤ a) (hc : 0 < c)
    (hy : D.value u C.entry ≠ 0) {t : ℝ} (ht : t ∈ Icc C.entry C.exitTime) :
    4*c ≤ velocity u t := by
  have h : 6*c < weighted u D.χ D.rate t / D.safe (mass u D.χ D.rate t) := by
    by_contra! h
    apply hy
    rw [← D.constantOn C ha hc ht]; exact D.step_zero _ h
  linarith [(abs_le.mp (D.reliable C ha hc ht).2).2]

theorem compulsory (C : Crossing u a b L R c) (ha : 0 ≤ a) (hc : 0 < c)
    (hv : 9*c ≤ velocity u C.entry) : D.value u C.entry = 1 := by
  apply D.step_one
  linarith [(abs_le.mp (D.reliable C ha hc (left_mem_Icc.mpr C.ordered.le)).2).1]

end Detector
end PredictiveMemory.BPhysical.ReturnGeometry
