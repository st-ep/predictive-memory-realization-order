import PredictiveMemory.Model
import PredictiveMemory.Filter
import Mathlib.MeasureTheory.SpecificCodomains.Pi

noncomputable section
open Set MeasureTheory Filter Real
open scoped NNReal

namespace PredictiveMemory.Bilinear

def law (l c : ℝ) : UnitLaw 2 1 where
  drift p := ![-l*p 0, -p 1]
  actuator _ p := ![1, c*p 0]
  readout p := p 1

@[simp] theorem field_fst (l c : ℝ) (p : State 2) (u : Control 1) :
    (law l c).field p u 0 = -l*p 0 + u.val 0 := by simp [law, UnitLaw.field]

@[simp] theorem field_snd (l c : ℝ) (p : State 2) (u : Control 1) :
    (law l c).field p u 1 = -p 1 + c*u.val 0*p 0 := by
  simp [law, UnitLaw.field]; ring

def signal (u : Input 1) (s : ℝ) : ℝ := ((inputRep u).val s).val 0

theorem signal_bound (u : Input 1) (s : ℝ) : |signal u s| ≤ 1 :=
  ((inputRep u).val s).property 0

theorem signal_int (u : Input 1) (a b : ℝ) : IntervalIntegrable (signal u) volume a b := by
  rw [intervalIntegrable_iff']
  have hm : Measurable (signal u) :=
    (measurable_pi_apply 0).comp (measurable_subtype_coe.comp (inputRep u).property)
  apply Integrable.mono' (g := fun _ : ℝ => (1 : ℝ)) (integrableOn_const (by simp))
    hm.aestronglyMeasurable
  exact .of_forall fun s => by simpa [Real.norm_eq_abs] using signal_bound u s

def statePath (l c : ℝ) (p : State 2) (u : Input 1) (t : ℝ) : State 2 :=
  ![response l (p 0) (signal u) t,
    response 1 (p 1) (fun s => c * signal u s * response l (p 0) (signal u) s) t]

theorem path_initial (l c : ℝ) (p : State 2) (u : Input 1) : statePath l c p u 0 = p := by
  ext i; fin_cases i <;> simp [statePath]

theorem forcing_int (l c : ℝ) (p : State 2) (u : Input 1) (t : ℝ) :
    IntervalIntegrable (fun s => c * signal u s * response l (p 0) (signal u) s) volume 0 t :=
  ((signal_int u 0 t).const_mul c).mul_continuousOn (response_ac _ _ (signal_int u 0 t)).continuousOn

theorem path_solves (l c : ℝ) (p : State 2) (u : Input 1) :
    Solves (law l c).field u (statePath l c p u) := by
  intro T t ht
  have h₁ := signal_int u 0 t
  have h₂ := forcing_int l c p u t
  have hi (j : Fin 2) : IntervalIntegrable
      (fun s => (law l c).field (statePath l c p u s) ((inputRep u).val s) j) volume 0 t := by
    fin_cases j
    · simpa [statePath, signal] using ((response_ac l (p 0) h₁).continuousOn.intervalIntegrable.const_mul (-l)).add h₁
    · simpa [statePath, signal] using
        ((response_ac 1 (p 1) h₂).continuousOn.intervalIntegrable.neg.add h₂)
  have hi' (j : Fin 2) := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mp (hi j)
  refine ⟨Integrable.of_eval hi', ?_⟩
  rw [path_initial]
  ext j
  rw [Pi.add_apply, eval_integral hi', integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht.1]
  fin_cases j
  · simpa [statePath, signal] using response_integral l (p 0) h₁
  · simpa [statePath, signal] using response_integral 1 (p 1) h₂

theorem path_in_cube {l c : ℝ} (hl : 1 ≤ l) (hc : |c| ≤ 1/2)
    {p : State 2} (hp : p ∈ cube 2) (u : Input 1) {t : ℝ} (ht : 0 ≤ t) :
    statePath l c p u t ∈ cube 2 := by
  have h₁ (s : ℝ) (hs : 0 ≤ s) : |response l (p 0) (signal u) s| ≤ 1 :=
    response_bound hs (hp 0) (signal_int u 0 s)
      (fun b _ => (signal_bound u b).trans (by linarith))
  intro j
  fin_cases j
  · exact h₁ t ht
  · apply response_bound ht (hp 1) (forcing_int l c p u t)
    intro s hs
    rw [abs_mul, abs_mul]
    calc
      |c| * |signal u s| * |response l (p 0) (signal u) s| ≤ (1/2 : ℝ) * 1 * 1 := by
        gcongr; exact signal_bound u s; exact h₁ s hs.1
      _ ≤ 1 * 1 := by norm_num

/-- Sharp enough on the whole complex tube for all components of the bilinear law. -/
private theorem tube_coord {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ tube n) (i : Fin n) :
    ‖z i‖ ≤ 5/4 := by
  obtain ⟨p, hp, h⟩ := hz
  have hnorm := norm_add_le (z i - (p i : ℂ)) (p i : ℂ)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at hnorm
  linarith [h i, hp i]

private theorem holo_linear {n : ℕ} (a : ℝ) (ha : |a| ≤ 2) (j : Fin n) :
    HasNormalizedExtension (fun x : State n => a * x j) := by
  refine ⟨fun z => (a : ℂ) * z j, (by fun_prop : Differentiable ℂ _).differentiableOn,
    fun z hz => ?_, fun x _ => by simp⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    |a| * ‖z j‖ ≤ 2 * (5/4) := by gcongr; exact tube_coord hz j
    _ ≤ 20 := by norm_num

theorem law_analytic {l c : ℝ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ 2) (hc : |c| ≤ 1/2) :
    (∀ i, HasNormalizedExtension (fun x => (law l c).drift x i)) ∧
    (∀ j i, HasNormalizedExtension (fun x => (law l c).actuator j x i)) ∧
    HasNormalizedExtension (law l c).readout := by
  constructor
  · intro i
    fin_cases i
    · exact holo_linear (-l) (by rw [abs_neg, abs_of_nonneg (by linarith)]; exact hl₂) 0
    · simpa [law] using holo_linear (n := 2) (-1) (by norm_num) 1
  constructor
  · intro j i
    fin_cases i
    · exact ⟨fun _ => 1, differentiableOn_const _, by simp, by simp [law]⟩
    · exact holo_linear c (by linarith) 0
  · simpa [law] using holo_linear (n := 2) 1 (by norm_num) 1

end PredictiveMemory.Bilinear
