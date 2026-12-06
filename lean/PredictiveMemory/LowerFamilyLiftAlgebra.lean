import PredictiveMemory.LowerFamilyCharacters
import PredictiveMemory.LowerFamilyExpansion
import Mathlib.RingTheory.Derivation.Lie

/-! The two variational lifts respect brackets on triangular fields. Hence pulse-word
coefficients apply unchanged to the writing and reading observables. -/
noncomputable section
open scoped BigOperators
open Finset MvPolynomial
namespace PredictiveMemory.LowerFamily

def D (n : ℕ) : Field n ≃ₗ[ℝ] Derivation ℝ (Poly n) (Poly n) := mkDerivationEquiv ℝ

private theorem D_X {n : ℕ} (V : Field n) (i : Fin (n+1)) : D n V (X i) = V i := mkDerivation_X ℝ V i

theorem D_apply {n : ℕ} (V : Field n) (p : Poly n) : D n V p = ∑ i, V i * pderiv i p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [derivation_C]
  | add p q hp hq => simp [map_add,hp,hq,mul_add,Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [Derivation.leibniz,D_X,hp]
    simp [pderiv_X,Pi.single_apply,mul_ite,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm,mul_comm]

theorem bracket_apply {n : ℕ} (V W : Field n) (i : Fin (n+1)) : bracket V W i = D n V (W i) - D n W (V i) := by
  rw [D_apply,D_apply]; rfl

theorem D_bracket {n : ℕ} (V W : Field n) : D n (bracket V W) = ⁅D n V, D n W⁆ := by
  apply MvPolynomial.derivation_ext; intro i; simp [D_X,Derivation.commutator_apply,bracket_apply]

private theorem bracket_leibniz {n : ℕ} (V W F : Field n) : bracket (bracket V W) F = bracket V (bracket W F)-bracket W (bracket V F) := by
  apply (D n).injective; simp only [map_sub,D_bracket]; apply Derivation.ext; intro p; simp only [Derivation.commutator_apply,Derivation.sub_apply,map_sub]; abel

def writeOp {n : ℕ} (V : Field n) : Module.End ℝ (Field n) where
  toFun := bracket V
  map_add' a b := by apply (D n).injective; simp only [D_bracket,map_add]; apply Derivation.ext; intro p; simp [Derivation.commutator_apply]; abel
  map_smul' c a := by apply (D n).injective; simp only [D_bracket,map_smul,RingHom.id_apply]; apply Derivation.ext; intro p; simp [Derivation.commutator_apply,smul_sub]

def readOp {n : ℕ} (V : Field n) : Module.End ℝ (Poly n) where
  toFun := readStep V
  map_add' a b := by simp [readStep,map_add,mul_add,Finset.sum_add_distrib]; abel
  map_smul' c a := by simp [readStep,(pderiv _).map_smul,Finset.smul_sum,smul_add]

private theorem read_apply {n : ℕ} (V : Field n) (p : Poly n) : readOp V p = D n V p + pderiv 0 (V 0) * p := by rw [D_apply]; rfl

/-- Every transverse component is independent of the first coordinate. -/
def Triangular {n : ℕ} (V : Field n) := ∀ i : Fin (n+1), i ≠ 0 → pderiv 0 (V i) = 0

private theorem D_basis0 {n : ℕ} : D n (basisField (0 : Fin (n+1))) = pderiv 0 := by
  apply MvPolynomial.derivation_ext; intro i; simp [D_X,basisField,atom,pderiv_X,Pi.single_apply]

private theorem comm_partial {n : ℕ} (V : Field n) (h : Triangular V) (p : Poly n) :
    pderiv 0 (D n V p) = D n V (pderiv 0 p) + pderiv 0 (V 0)*pderiv 0 p := by
  have hh := congrArg (fun d : Derivation ℝ (Poly n) (Poly n) => d p) (D_bracket (basisField (0 : Fin (n+1))) V)
  simp only [Derivation.commutator_apply,D_basis0] at hh
  rw [D_apply] at hh; simp only [bracket_basis] at hh
  have hf : (∑ i, pderiv 0 (V i) * pderiv i p) = pderiv 0 (V 0) * pderiv 0 p := by
    apply Finset.sum_eq_single 0
    · intro i _ hi; rw [h i hi,zero_mul]
    · simp
  rw [hf] at hh; rw [hh]; abel

private theorem partial_bracket {n : ℕ} (V W : Field n) (hv : Triangular V) (hw : Triangular W) (i : Fin (n+1)) :
    pderiv 0 (bracket V W i) = D n V (pderiv 0 (W i))-D n W (pderiv 0 (V i)) := by
  rw [bracket_apply,map_sub,comm_partial V hv,comm_partial W hw]
  by_cases hi : i=0
  · subst i; ring
  · simp [hv i hi,hw i hi]

theorem Triangular.bracket {n : ℕ} {V W : Field n} (hv : Triangular V) (hw : Triangular W) : Triangular (bracket V W) := by
  intro i hi; simp [partial_bracket _ _ hv hw,hv i hi,hw i hi]

private theorem A_triangular (n : ℕ) : Triangular (A n) := by
  intro i hi; simp [A,pderiv_X,hi]

private theorem B_triangular {n k : ℕ} (ξ : Units n k) : Triangular (B ξ) := by
  intro i hi; simp [B,atom,hi]

theorem LieExpr.triangular {n k : ℕ} (ξ : Units n k) (a : LieExpr) : Triangular (a.field ξ) := by
  induction a with
  | drift => exact A_triangular n
  | input => exact B_triangular ξ
  | add a b ha hb => intro i hi; simp [field,map_add,ha i hi,hb i hi]
  | scale c a ha => intro i hi; simp [field,(pderiv _).map_smul,ha i hi]
  | comm a b ha hb => exact ha.bracket hb

private theorem read_bracket {n : ℕ} (V W : Field n) (hv : Triangular V) (hw : Triangular W) :
    readOp (bracket V W) = readOp V * readOp W - readOp W * readOp V := by
  apply LinearMap.ext; intro p; simp only [LinearMap.sub_apply,Module.End.mul_apply,read_apply,partial_bracket _ _ hv hw,D_bracket,
    Derivation.commutator_apply,map_add,Derivation.leibniz,smul_eq_mul]; ring

private theorem write_bracket {n : ℕ} (V W : Field n) : writeOp (bracket V W) = writeOp V * writeOp W - writeOp W * writeOp V := by
  apply LinearMap.ext; intro p; exact bracket_leibniz ..

private theorem write_add {n : ℕ} (V W : Field n) : writeOp (V+W) = writeOp V + writeOp W := by
  apply LinearMap.ext; intro p; apply (D n).injective; change D n (bracket (V+W) p) = D n (bracket V p+bracket W p); simp only [D_bracket,map_add]; apply Derivation.ext; intro q; simp [Derivation.commutator_apply]; abel

private theorem write_smul {n : ℕ} (c : ℝ) (V : Field n) : writeOp (c • V) = c • writeOp V := by
  apply LinearMap.ext; intro p; apply (D n).injective; change D n (bracket (c • V) p) = D n (c • bracket V p); simp only [D_bracket,map_smul]; apply Derivation.ext; intro q; simp [Derivation.commutator_apply,smul_sub]

private theorem read_add {n : ℕ} (V W : Field n) : readOp (V+W) = readOp V + readOp W := by
  apply LinearMap.ext; intro p; simp only [LinearMap.add_apply,read_apply,map_add,Derivation.add_apply,Pi.add_apply,add_mul]; abel

private theorem read_smul {n : ℕ} (c : ℝ) (V : Field n) : readOp (c • V) = c • readOp V := by
  apply LinearMap.ext; intro p; simp only [LinearMap.smul_apply,read_apply,map_smul,Derivation.smul_apply,Pi.smul_apply,(pderiv _).map_smul,smul_mul_assoc,smul_add]

def signedPulse {n k : ℕ} (ξ : Units n k) (b : Bool) : Field n := A n + (sign b/8) • B ξ

private theorem pulse_combine {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) :
    ((1/2:ℝ) • (a+(1/8:ℝ) • b) + (1/2:ℝ) • (a+(-1/8:ℝ) • b) = a) ∧
    ((4:ℝ) • (a+(1/8:ℝ) • b) + (-4:ℝ) • (a+(-1/8:ℝ) • b) = b) := by constructor <;> module

theorem write_expansion {n k : ℕ} (ξ : Units n k) (a : LieExpr) :
    LieExpr.termsValue (fun s => writeOp (signedPulse ξ s)) a.expand = writeOp (a.field ξ) := by
  rw [LieExpr.realize_expansion]; induction a with
  | drift => simpa [LieExpr.interpret,LieExpr.field,signedPulse,write_add,write_smul,sign] using (pulse_combine (writeOp (A n)) (writeOp (B ξ))).1
  | input => simpa [LieExpr.interpret,LieExpr.field,signedPulse,write_add,write_smul,sign] using (pulse_combine (writeOp (A n)) (writeOp (B ξ))).2
  | add a b ha hb => simp [LieExpr.interpret,LieExpr.field,write_add,ha,hb]
  | scale c a ha => simp [LieExpr.interpret,LieExpr.field,write_smul,ha]
  | comm a b ha hb => simp [LieExpr.interpret,LieExpr.field,write_bracket,ha,hb]

theorem read_expansion {n k : ℕ} (ξ : Units n k) (a : LieExpr) :
    LieExpr.termsValue (fun s => readOp (signedPulse ξ s)) a.expand = readOp (a.field ξ) := by
  rw [LieExpr.realize_expansion]; induction a with
  | drift => simpa [LieExpr.interpret,LieExpr.field,signedPulse,read_add,read_smul,sign] using (pulse_combine (readOp (A n)) (readOp (B ξ))).1
  | input => simpa [LieExpr.interpret,LieExpr.field,signedPulse,read_add,read_smul,sign] using (pulse_combine (readOp (A n)) (readOp (B ξ))).2
  | add a b ha hb => simp [LieExpr.interpret,LieExpr.field,read_add,ha,hb]
  | scale c a ha => simp [LieExpr.interpret,LieExpr.field,read_smul,ha]
  | comm a b ha hb => simp [LieExpr.interpret,LieExpr.field,read_bracket,ha,hb,LieExpr.triangular]

end PredictiveMemory.LowerFamily
