import PredictiveMemory.CubicPhysicalMixture
import PredictiveMemory.BPhysical
import PredictiveMemory.CubicLeafCount

noncomputable section
open Real Filter Set Finset
open scoped NNReal
namespace PredictiveMemory.CubicExperiment.PhaseGate
open BPhysical Packing Separated ScoreDesign
variable {k S : ℕ} {D : ScoreDesign k S}

private def silent : Cascade := by
  let z := (TubeFunction.zero 2).widen (show (0:ℝ) ≤ 1 by norm_num)
  let f := (TubeFunction.zero 4).widen (show (0:ℝ) ≤ 1 by norm_num)
  exact ⟨fun _ => 1,fun _ => ⟨le_rfl,by norm_num⟩,fun _ => z,fun _ => rfl,
    f,f,z,rfl,z,z,z,z,z⟩

/-- Reindex a possibly empty signed family for the strictly positive
population constructor. The additional atom has a zero coefficient. -/
theorem reindex_cascades {I : Type} [Fintype I] (weight : I → ℝ) (C : I → Cascade) :
    ∃ (k : ℕ) (v : Fin (k+1) → ℝ) (Z : Fin (k+1) → Cascade),
      coefficientMass v=(∑ i, |weight i|) ∧ ∀ u (t : ℝ≥0),
        (∑ i, v i*((Z i).term u t/(1/8192)^4))=∑ i,weight i*((C i).term u t/(1/8192)^4) := by
  classical
  let e := (Fintype.equivFin I).symm
  let v : Fin (Fintype.card I+1) → ℝ := Fin.cons 0 (fun i => weight (e i))
  let Z : Fin (Fintype.card I+1) → Cascade := Fin.cons silent (fun i => C (e i))
  refine ⟨_,v,Z,?_,?_⟩
  · rw [coefficientMass,Fin.sum_univ_succ]; simp only [v,Fin.cons_zero,Fin.cons_succ,abs_zero,zero_add]
    exact e.sum_comp (fun i => |weight i|)
  · intro u t; rw [Fin.sum_univ_succ]; simp only [Z,v,Fin.cons_zero,Fin.cons_succ,zero_mul,zero_add]
    exact e.sum_comp (fun i => weight i*((C i).term u t/(1/8192)^4))

theorem wire_expansion (P : KernelSeries D) (T : Fin S → ReturnRows.Table)
    (E : Fin S → Bool → Expansion (Fin (2*k+1))) {θ : ℝ} (hθ : 0 < θ)
    (cap : 16384*((2*k-1:ℕ):ℝ)*θ ≤ 1) :
    ∃ (j : ℕ) (v : Fin (j+1) → ℝ) (Z : Fin (j+1) → Cascade),
      coefficientMass v=∑ l,(leafMix P (T l) (E l) θ).mass ∧ ∀ u (t : ℝ≥0),
        (∑ i,v i*((Z i).term u t/(1/8192)^4))=wireScore D T E θ u t := by
  classical
  let M := fun l => leafMix P (T l) (E l) θ
  let I := (l : Fin S) × (M l).Atom
  let weight := fun p : I => (M p.1).coeff p.2
  let plant := fun p : I => actual P (T p.1) (E p.1) p.2 hθ cap
  obtain ⟨j,v,Z,cost,exactness⟩ := reindex_cascades weight plant
  refine ⟨j,v,Z,cost.trans ?_,fun u t => (exactness u t).trans ?_⟩
  · exact Fintype.sum_sigma ..
  · rw [Fintype.sum_sigma,wireScore]
    exact sum_congr rfl fun l _ => leaf_law P (T l) (E l) hθ cap u t

theorem physical_cost {s q : ℕ} {K U J : ℝ} (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (n1 : 1 ≤ (N:ℝ)) (lg : 1 ≤ log N)
      {S : ℕ} {D : ScoreDesign s S} (P : KernelSeries D) (T : Fin S → ReturnRows.Table)
      (E : Fin S → Bool → Expansion (Fin (2*s+1))) {θ : ℝ} (hp : 0 < θ),
      (S:ℝ) ≤ (N:ℝ)^q →
      P.span.mass^2*P.delay.mass*P.smoothing.mass ≤ exp (K*N*log N) →
      (∀ l,(T l).mass ≤ exp N) → (∀ l v,(E l v).mass ≤ exp (U*N)) → -log θ ≤ J*N →
      log (1+∑ l,(leafMix P (T l) (E l) θ).mass)-4*log (1/8192) ≤ C*N*log N := by
  let m := 2*s-1
  let B := |log (boxPrice s)|+|U|+(m:ℝ)*(log 2+|J|)
  let C := (q:ℝ)+K+1+2*B+log 2+4*log 8192
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have l8 : 0 < log 8192 := log_pos (by norm_num)
  have bp : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro N n1 lg S D P T E θ hp sc poles tables spatial th
  have nn := zero_lt_one.trans_le n1
  have ws (j) (a) : boxPrice s*(E j a).mass*(2/θ)^m ≤ exp (B*N) := by
    have boxp : 0 < boxPrice s := by unfold boxPrice; positivity
    have wt : (2/θ)^m=exp ((m:ℝ)*(log 2-log θ)) := by rw [← log_div (by norm_num) hp.ne',exp_nat_mul,exp_log (by positivity)]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (spatial j a) boxp.le) (by positivity : (0:ℝ) ≤ (2/θ)^m)).trans
    rw [wt,← exp_log boxp,← exp_add,← exp_add]
    apply exp_le_exp.mpr
    have ln := le_mul_of_one_le_right (abs_nonneg (log (boxPrice s))) n1
    have L := le_mul_of_one_le_right l2.le n1
    have u := mul_le_mul_of_nonneg_right (le_abs_self U) nn.le
    have j' := th.trans (mul_le_mul_of_nonneg_right (le_abs_self J) nn.le)
    dsimp only [B]
    nlinarith only [ln,le_abs_self (log (boxPrice s)),u,mul_le_mul_of_nonneg_left (add_le_add L j') (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  let L := K*(N:ℝ)*log N
  let H := L+(N:ℝ)+2*(B*N)
  have leaf (j : Fin S) : (leafMix P (T j) (E j) θ).mass ≤ exp H := by
    rw [leaf_mass _ _ _ hp]
    have w0 (a) : 0 ≤ boxPrice s*(E j a).mass*(2/θ)^m := by
      dsimp [boxPrice,Expansion.mass]; positivity [sum_nonneg (s:=univ) (fun i _ => abs_nonneg ((E j a).weight i))]
    apply (mul_le_mul (mul_le_mul (mul_le_mul poles (tables j) (sum_nonneg (fun _ _ => abs_nonneg _)) (exp_pos _).le)
      (ws j false) (w0 false) (by positivity)) (ws j true) (w0 true) (by positivity)).trans_eq
    rw [← exp_add,← exp_add,← exp_add]; dsimp only [H,L]; congr 1; ring
  have ss := sum_le_sum (s:=Finset.univ) fun j _ => leaf j
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ss
  have poweq : (N:ℝ)^q=exp ((q:ℝ)*log N) := by rw [exp_nat_mul,exp_log nn]
  have tot : (∑ j, (leafMix P (T j) (E j) θ).mass) ≤ exp ((q:ℝ)*log N+H) := by
    rw [exp_add,← poweq]
    exact ss.trans (mul_le_mul_of_nonneg_right sc (exp_pos _).le)
  have hk' : 0 ≤ H := by dsimp [H,L]; positivity [zero_le_one.trans lg]
  have grow : 1 ≤ exp ((q:ℝ)*log N+H) := one_le_exp (by positivity [zero_le_one.trans lg])
  have total0 : 0 ≤ ∑ j,(leafMix P (T j) (E j) θ).mass :=
    sum_nonneg fun j _ => sum_nonneg fun i _ => abs_nonneg _
  have total := log_le_log (show 0 < 1+∑ j,(leafMix P (T j) (E j) θ).mass by linarith only [total0])
    (show 1+∑ j,(leafMix P (T j) (E j) θ).mass ≤ 2*exp ((q:ℝ)*log N+H) by linarith only [tot,grow])
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at total
  rw [one_div,Real.log_inv]
  have nl := le_mul_of_one_le_right nn.le lg
  have ln := le_mul_of_one_le_left (zero_le_one.trans lg) n1
  have m1 := one_le_mul_of_one_le_of_one_le n1 lg
  dsimp only [H,L] at total
  dsimp only [C]
  nlinarith only [total,mul_le_mul_of_nonneg_left ln (Nat.cast_nonneg q : (0:ℝ) ≤ q),
    mul_le_mul_of_nonneg_left nl bp,nl,mul_le_mul_of_nonneg_left m1 l2.le,mul_le_mul_of_nonneg_left m1 l8.le]

end PredictiveMemory.CubicExperiment.PhaseGate
