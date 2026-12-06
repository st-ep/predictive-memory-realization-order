import PredictiveMemory.LowerChartReality
import PredictiveMemory.LowerFamilyCharts
import PredictiveMemory.LowerJointInverse

/-! A common baseline writer, including the zero-input reserve after each
signed program, evolved by the physical real branch of the local row charts. -/
noncomputable section
open Set Metric Filter Matrix MvPolynomial
open scoped NNReal Topology
namespace PredictiveMemory.LowerFamily.PulseLift
open LowerPulse

def eventField {n k : ℕ} (ξ : Units n k) : Option Bool → Field n
  | none => A n
  | some b => signedPulse ξ b

theorem drift_partial_bound {n : ℕ} (z : Coord ℂ n) (i j : Fin (n+1)) :
    ‖aeval z (pderiv j (A n i))‖ ≤ 2 := by
  simp only [A,pderiv_C_mul,pderiv_X,map_mul,aeval_C,Pi.single_apply]
  split_ifs <;> simp [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ rate i by linarith [(rate_bounds i).1]),
    (rate_bounds i).2]

theorem event_write_bound {n k : ℕ} (hk : 0<k) (ξ : Units n k) (b : State (n+1)) (hb : ‖b‖≤1)
    (s : Option Bool) (z : Coord ℂ (extra n)) (hz : ‖z‖ ≤ 1) :
    ‖evalField (writeField b (eventField ξ s)) z‖ ≤ size n := by
  cases s with
  | some s => exact write_bound hk ξ s b hb z hz
  | none =>
    change ‖evalField (writeField b (A n)) z‖ ≤ size n
    have hx := (base_norm z).trans hz
    apply (pi_norm_le_iff_of_nonneg (size_pos n).le).mpr
    intro i
    refine Fin.addCases (m:=n+1) (n:=n+1) (fun j => ?_) (fun j => ?_) i
    · simp only [evalField,writeField,Fin.addCases_left,outer,aeval_rename]
      exact (norm_le_pi_norm (evalField (A n) (z ∘ xSlot)) j).trans
        ((gain_radius hk ξ _ (by linarith)).1.trans (by unfold size; linarith [Nat.cast_nonneg (α:=ℝ) n]))
    · simp only [evalField,writeField,Fin.addCases_right,map_neg,map_sum,map_mul,outer,aeval_rename,norm_neg]
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _ : Fin (n+1), (2:ℝ)*2 := Finset.sum_le_sum fun a _ => by
          rw [norm_mul]; exact mul_le_mul (row_bound b hb z hz a) (drift_partial_bound _ _ _) (norm_nonneg _) (by norm_num)
        _ ≤ _ := by simp [size]; linarith [Nat.cast_nonneg (α:=ℝ) n]

def baselineChart {n k : ℕ} (hk : 0<k) (ξ : Units n k) (b : State (n+1)) (hb : ‖b‖≤1)
    (s : Option Bool) : PulseChart (writeField b (eventField ξ s)) (1/2) (timeRadius n) (size n) :=
  boundedChart _ (event_write_bound hk ξ b hb s)

theorem baselineChart_signed {n k : ℕ} (hk : 0<k) (ξ : Units n k) (b : State (n+1)) (hb : ‖b‖≤1)
    (s : Bool) : baselineChart hk ξ b hb (some s) = writeChart hk ξ b hb s := rfl

def rowObservable {n k : ℕ} (ξ : Units n k) (b : State (n+1)) (z : Coord ℂ (extra n)) : ℂ :=
  aeval z (writeObs b (B ξ))

theorem observable_bound {n k : ℕ} (hk : 0<k) (ξ : Units n k) (b : State (n+1)) (hb : ‖b‖≤1)
    {z : Coord ℂ (extra n)} (hz : ‖z‖≤1) : ‖rowObservable ξ b z‖ ≤ 2*(n+1:ℝ) := by
  simp only [rowObservable,writeObs,map_sum,map_mul,outer,aeval_rename]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin (n+1), (2:ℝ)*1 := Finset.sum_le_sum fun j _ => by
      rw [norm_mul]
      exact mul_le_mul (row_bound b hb z hz j) ((norm_le_pi_norm (evalField (B ξ) (z ∘ xSlot)) j).trans
        (gain_radius hk ξ _ ((base_norm z).trans (hz.trans (by norm_num)))).2) (norm_nonneg _) (by norm_num)
    _ = _ := by simp; ring

theorem observable_lip {n k : ℕ} (hk : 0<k) (ξ : Units n k) (b : State (n+1)) (hb : ‖b‖≤1) :
    LipschitzOnWith (8*(n+1:ℝ≥0)) (rowObservable ξ b) (closedBall 0 (1/2)) := by
  have hdiff : Differentiable ℂ (rowObservable ξ b) := fun z => (hasFDeriv_poly _ z).differentiableAt
  apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le (fun z _ => hdiff z) _ (convex_closedBall 0 _)
  intro z hz
  have bound (w : Coord ℂ (extra n)) (hw : w∈ball z (1/2:ℝ)) : ‖rowObservable ξ b w‖ ≤ 2*(n+1:ℝ) := by
    apply observable_bound hk ξ b hb
    rw [mem_ball,dist_eq_norm] at hw
    have ha := norm_add_le (w-z) z
    rw [sub_add_cancel] at ha
    linarith [mem_closedBall_zero_iff.mp hz]
  have h := Complex.norm_fderiv_le_div_of_mapsTo_ball
    (f:=rowObservable ξ b) (R₂:=4*(n+1:ℝ)) (hdiff.differentiableOn (s:=ball z (1/2:ℝ)))
    (fun w hw => (show dist _ _ ≤ _ by rw [dist_eq_norm]; exact (norm_sub_le _ _).trans (by linarith [bound w hw,bound z (mem_ball_self (by norm_num))])))
    (by norm_num : (0:ℝ)<1/2)
  exact_mod_cast (show ‖fderiv ℂ (rowObservable ξ b) z‖ ≤ 8*(n+1:ℝ) by linarith)

end PredictiveMemory.LowerFamily.PulseLift

namespace PredictiveMemory.LowerPulse

def runCharts {α : Type*} {m : ℕ} {Q : α → Fin m → MvPolynomial (Fin m) ℝ} {R δ B : ℝ}
    (C : ∀c, PulseChart (Q c) R δ B) (cs : List (α × ℝ≥0)) (x : Fin m → ℂ) : Fin m → ℂ :=
  cs.foldl (fun z e => (C e.1).flow (((e.2:ℝ):ℂ),z)) x

/-- Every partial schedule stays close in the sup norm, independently of the
number of intervals. This estimate also applies to augmented inverse rows. -/
theorem runCharts_bound {α : Type*} {m : ℕ} {Q : α → Fin m → MvPolynomial (Fin m) ℝ} {R δ B : ℝ}
    (C : ∀c, PulseChart (Q c) R δ B) (hB : 0≤B) (cs : List (α × ℝ≥0)) (x : Fin m → ℂ)
    (hτ : ∀e∈cs, (e.2:ℝ)<δ) (hsize : ‖x‖ + ((cs.map Prod.snd).sum:ℝ≥0)*B < R/2) :
    ‖runCharts C cs x - x‖ ≤ ((cs.map Prod.snd).sum:ℝ≥0)*B := by
  induction cs generalizing x with
  | nil => simp [runCharts]
  | cons e cs ih =>
    simp only [List.map_cons,List.sum_cons,NNReal.coe_add] at hsize ⊢
    have htl : 0≤(((cs.map Prod.snd).sum:ℝ≥0):ℝ)*B := mul_nonneg (NNReal.coe_nonneg _) hB
    let y := (C e.1).flow (((e.2:ℝ):ℂ),x)
    have hs : ‖y-x‖ ≤ (e.2:ℝ)*B := by
      simpa [y,Complex.norm_of_nonneg e.2.2] using (C e.1).flow_displacement
        (z:=((e.2:ℝ):ℂ)) (x:=x) (by simpa [Complex.norm_of_nonneg e.2.2] using hτ e (by simp))
        (by have hp : 0 ≤ (e.2:ℝ)*B := mul_nonneg e.2.2 hB; nlinarith only [hsize,htl,hp])
    have hy : ‖y‖≤‖x‖+(e.2:ℝ)*B := by
      have h := norm_add_le (y-x) x
      rw [sub_add_cancel] at h
      linarith
    have hi := ih y (fun e he => hτ e (List.mem_cons_of_mem _ he)) (by nlinarith)
    change ‖runCharts C cs y-x‖ ≤ _
    exact (norm_sub_le_norm_sub_add_norm_sub _ y _).trans (by nlinarith)

end PredictiveMemory.LowerPulse
