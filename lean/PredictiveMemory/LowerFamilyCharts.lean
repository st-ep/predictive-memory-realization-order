import PredictiveMemory.LowerFamilyLifts
import PredictiveMemory.LowerFamilyBounds

/-! Uniform complex charts for the two concrete variational lifts. -/
noncomputable section
open Finset Set Metric MvPolynomial
open scoped NNReal
namespace PredictiveMemory.LowerFamily.PulseLift

def size (n : ℕ) : ℝ := 20*(n+2)

def timeRadius (n : ℕ) : ℝ := 1/(16*size n)

theorem size_pos (n : ℕ) : 0<size n := by unfold size; positivity

theorem timeRadius_pos (n : ℕ) : 0<timeRadius n := by unfold timeRadius; positivity [size_pos n]

theorem pulse_bound {n k : ℕ} (hk : 0<k) (ξ : Units n k) (s : Bool)
    (z : Coord ℂ n) (hz : ‖z‖ ≤ 2) : ‖evalField (signedPulse ξ s) z‖ ≤ 5 := by
  obtain ⟨hA,hB⟩ := gain_radius hk ξ z hz
  rw [signedPulse,add_eval,smul_eval]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_sign]
  norm_num; linarith

theorem partial_bound {n k : ℕ} (hk : 0<k) (ξ : Units n k) (s : Bool) (z : Coord ℂ n)
    (hz : ‖z‖≤1) (i j : Fin (n+1)) : ‖aeval z (pderiv j (signedPulse ξ s i))‖ ≤ 10 := by
  let Q := signedPulse ξ s
  let v : Coord ℂ n := Pi.single j 1
  have hD := cauchy_field Q (r:=1) (δ:=1) (M:=5) (by norm_num) z hz
    (fun w hw => pulse_bound hk ξ s w (by linarith))
  have hv : ‖v‖=1 := by change (‖Pi.single (M:=fun _ : Fin (n+1) => ℂ) j 1‖₊ : ℝ)=1; rw [Pi.nnnorm_single]; norm_num
  have hp : (fderiv ℂ (evalField Q) z v) i = aeval z (pderiv j (Q i)) := by
    rw [(hasFDeriv_field Q z).fderiv]; simp [v,differential,ContinuousLinearMap.sum_apply,Pi.single_apply,mul_ite]
  rw [← hp]
  exact (norm_le_pi_norm _ _).trans (((fderiv ℂ _ z).le_opNorm _).trans (by rw [hv,mul_one]; linarith))

theorem base_norm {n : ℕ} (z : Coord ℂ (extra n)) : ‖z ∘ xSlot‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm z (xSlot i)

theorem row_bound {n : ℕ} (b : State (n+1)) (hb : ‖b‖≤1) (z : Coord ℂ (extra n))
    (hz : ‖z‖≤1) (i : Fin (n+1)) : ‖aeval z (row b i)‖ ≤ 2 := by
  simp only [row,map_add,aeval_C,aeval_X]
  exact (norm_add_le _ _).trans (by change ‖((b i : ℝ):ℂ)‖ + _ ≤ _; rw [Complex.norm_real]; linarith [(norm_le_pi_norm b i).trans hb,(norm_le_pi_norm z (ySlot i)).trans hz])

theorem write_bound {n k : ℕ} (hk : 0<k) (ξ : Units n k) (s : Bool)
    (b : State (n+1)) (hb : ‖b‖≤1) (z : Coord ℂ (extra n)) (hz : ‖z‖≤1) :
    ‖evalField (writeField b (signedPulse ξ s)) z‖ ≤ size n := by
  have hx := (base_norm z).trans hz
  apply (pi_norm_le_iff_of_nonneg (size_pos n).le).mpr
  intro i; refine Fin.addCases (m:=n+1) (n:=n+1) (fun j => ?_) (fun j => ?_) i
  · simp only [evalField,writeField,Fin.addCases_left,outer,aeval_rename]
    exact (norm_le_pi_norm (evalField (signedPulse ξ s) (z ∘ xSlot)) j).trans
      ((pulse_bound hk ξ s _ (by linarith)).trans (by unfold size; linarith [Nat.cast_nonneg (α:=ℝ) n]))
  · simp only [evalField,writeField,Fin.addCases_right,map_neg,map_sum,map_mul,outer,aeval_rename,norm_neg]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : Fin (n+1), (2:ℝ)*10 := Finset.sum_le_sum fun a _ => by
        rw [norm_mul]; exact mul_le_mul (row_bound b hb z hz a) (partial_bound hk ξ s _ hx a j) (norm_nonneg _) (by norm_num)
      _ ≤ _ := by simp [size]; ring_nf; linarith

theorem read_bound {n k : ℕ} (hk : 0<k) (ξ : Units n k) (s : Bool)
    (z : Coord ℂ (extra n)) (hz : ‖z‖≤1) : ‖evalField (readField (signedPulse ξ s)) z‖ ≤ size n := by
  have hx := (base_norm z).trans hz
  apply (pi_norm_le_iff_of_nonneg (size_pos n).le).mpr
  intro i; refine Fin.addCases (m:=n+1) (n:=n+1) (fun j => ?_) (fun j => ?_) i
  · simp only [evalField,readField,Fin.addCases_left,outer,aeval_rename]
    exact (norm_le_pi_norm (evalField (signedPulse ξ s) (z ∘ xSlot)) j).trans
      ((pulse_bound hk ξ s _ (by linarith)).trans (by unfold size; linarith [Nat.cast_nonneg (α:=ℝ) n]))
  · simp only [evalField,readField,Fin.addCases_right]
    split_ifs with h
    · subst j; simp only [map_mul,map_add,map_one,aeval_X,outer,aeval_rename,norm_mul]
      have hv : ‖1+z (ySlot (0 : Fin (n+1)))‖≤2 := (norm_add_le _ _).trans (by simp only [norm_one]; linarith [(norm_le_pi_norm z (ySlot (0 : Fin (n+1)))).trans hz])
      apply (mul_le_mul hv (partial_bound hk ξ s _ hx 0 0) (norm_nonneg _) (by norm_num)).trans
      unfold size; linarith [Nat.cast_nonneg (α:=ℝ) n]
    · simpa using (size_pos n).le

def boundedChart {n m : ℕ} (Q : Field m) (hb : ∀ z : Coord ℂ m, ‖z‖≤1 → ‖evalField Q z‖≤size n) :
    LowerPulse.PulseChart Q (1/2) (timeRadius n) (size n) := by
  let K : ℝ≥0 := ⟨4*size n, by positivity [size_pos n]⟩
  apply LowerPulse.polynomialChart Q (K:=K) (by norm_num) (timeRadius_pos _) (size_pos _).le
  · unfold timeRadius; rw [div_mul_eq_mul_div]; field_simp [ne_of_gt (size_pos n)]; norm_num
  · change (1/(16*size n))*(4*size n) ≤ 1/2; field_simp [ne_of_gt (size_pos n)]; norm_num
  · intro z hz; exact hb z (by linarith)
  · apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜:=ℂ)
    · exact fun z _ => (hasFDeriv_field Q z).differentiableAt
    · intro z hz; change ‖fderiv ℂ (evalField Q) z‖ ≤ 4*size n
      have h := cauchy_field Q (r:=1/2) (δ:=1/2) (by norm_num) z (mem_closedBall_zero_iff.mp hz)
        (fun w hw => hb w (by linarith))
      linarith
    · exact convex_closedBall ..

def writeChart {n k : ℕ} (hk : 0<k) (ξ : Units n k) (b : State (n+1)) (hb : ‖b‖≤1) (s : Bool) :=
  boundedChart _ (write_bound hk ξ s b hb)

def readChart {n k : ℕ} (hk : 0<k) (ξ : Units n k) (s : Bool) :=
  boundedChart _ (read_bound hk ξ s)

end PredictiveMemory.LowerFamily.PulseLift
