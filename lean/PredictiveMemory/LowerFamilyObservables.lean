import PredictiveMemory.LowerFamilyTests
import PredictiveMemory.LowerFamilyCharts

/-! Scalar observables of the actual lifted signed polynomial pulses. -/
noncomputable section
open Finset Set Metric MvPolynomial
namespace PredictiveMemory.LowerFamily.PulseLift
open LieExpr

def embed {n : ℕ} (x y : Coord ℂ n) : Coord ℂ (extra n) := Fin.addCases (m:=n+1) (n:=n+1) x y

@[simp] theorem embed_x {n : ℕ} (x y : Coord ℂ n) (i : Fin (n+1)) : embed x y (xSlot i) = x i := by simp [embed,xSlot]
@[simp] theorem embed_y {n : ℕ} (x y : Coord ℂ n) (i : Fin (n+1)) : embed x y (ySlot i) = y i := by simp only [embed,ySlot,Fin.addCases_right]

theorem embed_norm {n : ℕ} {x y : Coord ℂ n} {r : ℝ} (hx : ‖x‖≤r) (hy : ‖y‖≤r) : ‖embed x y‖≤r := by
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hx)).mpr; intro i
  refine Fin.addCases (m:=n+1) (n:=n+1) (motive:=fun j => ‖embed x y j‖≤r) (fun j => ?_) (fun j => ?_) i
  · change ‖embed x y (xSlot j)‖≤r; rw [embed_x]; exact (norm_le_pi_norm x j).trans hx
  · change ‖embed x y (ySlot j)‖≤r; rw [embed_y]; exact (norm_le_pi_norm y j).trans hy

def writeValue {n : ℕ} (b : State (n+1)) (z : Coord ℂ (extra n)) : Field n →ₗ[ℝ] ℂ where
  toFun V := aeval z (writeObs b V)
  map_add' a c := by simp [writeObs,mul_add,Finset.sum_add_distrib]
  map_smul' c a := by simp [writeObs,← C_mul',Finset.mul_sum,Complex.real_smul,mul_left_comm]

def readValue {n : ℕ} (z : Coord ℂ (extra n)) : Poly n →ₗ[ℝ] ℂ where
  toFun p := aeval z (readObs p)
  map_add' a c := by simp [readObs,mul_add]
  map_smul' c a := by simp [readObs,←C_mul',Complex.real_smul,mul_left_comm]

theorem read_embed {n : ℕ} (x y : Coord ℂ n) (p : Poly n) :
    aeval (embed x y) (readObs p) = (1+y 0)*aeval x p := by
  simp only [readObs,map_mul,map_add,map_one,aeval_X,embed_y,outer,aeval_rename]
  rw [show embed x y ∘ xSlot=x from funext (embed_x x y)]

theorem write_embed {n : ℕ} (b : State (n+1)) (x y : Coord ℂ n) (V : Field n) :
    aeval (embed x y) (writeObs b V) = ∑ i, ((b i:ℂ)+y i)*aeval x (V i) := by
  simp only [writeObs,row,map_sum,map_mul,map_add,aeval_X,aeval_C,embed_y,outer,aeval_rename]
  rw [show embed x y ∘ xSlot=x from funext (embed_x x y)]
  rfl

private theorem map_terms {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℂ) (Q : Bool → Module.End ℝ E) (xs : List Term) (v : E) :
    L (termsValue Q xs v) = (xs.map (fun t => (t.1:ℂ)*L (wordValue Q t.2 v))).sum := by
  induction xs with
  | nil => simp [termsValue]
  | cons a xs ih =>
    simp only [termsValue,List.map_cons,List.sum_cons,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,Complex.real_smul] at *
    rw [ih]

theorem read_lie_sum {n k : ℕ} (ξ : Units n k) (z : Coord ℂ (extra n)) (bs : List (Index n k)) :
    aeval z (readObs (readProducts ξ bs)) =
    ((selectorWords bs).map fun t => (t.1:ℂ) *
      LowerPulse.lieWord (fun s => readField (signedPulse ξ s)) t.2.reverse (fun y => aeval y (readObs 1)) z).sum := by
  simp only [read_word,List.reverse_reverse]; rw [← read_product_word]
  exact map_terms (readValue z) _ _ _

theorem write_lie_sum {n k : ℕ} (ξ : Units n k) (b : State (n+1)) (z : Coord ℂ (extra n)) (bs : List (Index n k)) :
    aeval z (writeObs b (writeProducts ξ bs)) =
    ((selectorWords bs).map fun t => (t.1:ℂ) *
      LowerPulse.lieWord (fun s => writeField b (signedPulse ξ s)) t.2.reverse (fun y => aeval y (writeObs b (B ξ))) z).sum := by
  simp only [write_word,List.reverse_reverse]; rw [← write_product_word]
  exact map_terms (writeValue b z) _ _ _

theorem translation_lie_sum {n k : ℕ} (ξ : Units n k) (b : State (n+1)) (z : Coord ℂ (extra n)) (j : Fin (n+1)) :
    aeval z (writeObs b (translation ξ j)) =
    ((translationWords j).map fun t => (t.1:ℂ) *
      LowerPulse.lieWord (fun s => writeField b (signedPulse ξ s)) t.2.reverse (fun y => aeval y (writeObs b (B ξ))) z).sum := by
  simp only [write_word,List.reverse_reverse]; rw [← translation_word]
  exact map_terms (writeValue b z) _ _ _

theorem write_observable_bound {n k : ℕ} (hk : 0<k) (ξ : Units n k) (b : State (n+1)) (hb : ‖b‖≤1)
    (z : Coord ℂ (extra n)) (hz : ‖z‖≤1) : ‖aeval z (writeObs b (B ξ))‖ ≤ size n := by
  have hx := (base_norm z).trans hz
  have hB := (gain_radius hk ξ (z ∘ xSlot) (by linarith)).2
  simp only [writeObs,map_sum,map_mul,outer,aeval_rename]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin (n+1), (2:ℝ)*1 := Finset.sum_le_sum fun i _ => by
      rw [norm_mul]; exact mul_le_mul (row_bound b hb z hz i) ((norm_le_pi_norm (evalField (B ξ) (z ∘ xSlot)) i).trans hB) (norm_nonneg _) (by norm_num)
    _ ≤ _ := by simp [size]; linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem read_observable_bound {n : ℕ} (z : Coord ℂ (extra n)) (hz : ‖z‖≤1) :
    ‖aeval z (readObs (1:Poly n))‖ ≤ size n := by
  simp only [readObs,map_one,mul_one,map_add,aeval_X]
  apply (norm_add_le _ _).trans; simp only [norm_one]
  unfold size; linarith [(norm_le_pi_norm z (ySlot (0:Fin (n+1)))).trans hz,Nat.cast_nonneg (α:=ℝ) n]

theorem pulse_first_direction {n k : ℕ} (ξ : Units n k) (s : Bool) (x : Coord ℂ n) :
    fderiv ℂ (evalField (signedPulse ξ s)) x (Pi.single 0 1) =
      Pi.single 0 (aeval x (pderiv 0 (signedPulse ξ s 0))) := by
  have hT : Triangular (signedPulse ξ s) := by
    intro i hi; have ha : pderiv 0 (A n i)=0 := LieExpr.triangular ξ drift i hi
    have hb : pderiv 0 (B ξ i)=0 := LieExpr.triangular ξ input i hi
    simp only [signedPulse,Pi.add_apply,Pi.smul_apply,map_add,(pderiv _).map_smul,ha,hb,smul_zero,add_zero]
  ext1 i; rw [(hasFDeriv_field _ _).fderiv]; by_cases hi : i=0
  · subst i; simp [differential,ContinuousLinearMap.sum_apply,Pi.single_apply,mul_ite]
  · simp [differential,ContinuousLinearMap.sum_apply,Pi.single_apply,mul_ite,hi,hT i hi]

end PredictiveMemory.LowerFamily.PulseLift
