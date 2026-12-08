import PredictiveMemory.BExperimentPhysicalCompare
import PredictiveMemory.BExperimentPhysicalScales

/-! Error from replacing all internal moments, before expanding any
physical poles. This estimate is uniform in all observation times. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped BigOperators Topology
namespace PredictiveMemory.CubicExperiment.PhaseGate
open BPhysical ScoreDesign Separated

theorem pair_sum_bound {I J : Type} [Fintype I] [Fintype J] (w : I → ℝ) (v : J → ℝ)
    (f f' : I → ℝ) (g g' : J → ℝ) {δ : ℝ}
    (h : ∀ i j, |f' i*g' j-f i*g j| ≤ δ) :
    |(∑ i,w i*f' i)*(∑ j,v j*g' j)-(∑ i,w i*f i)*(∑ j,v j*g j)| ≤
      (∑ i,|w i|)*(∑ j,|v j|)*δ := by
  have eq : (∑ i,w i*f' i)*(∑ j,v j*g' j)-(∑ i,w i*f i)*(∑ j,v j*g j) =
      ∑ i, ∑ j,w i*v j*(f' i*g' j-f i*g j) := by
    rw [Fintype.sum_mul_sum,Fintype.sum_mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [eq]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ i,∑ j, |w i| *|v j| *δ := by
          apply Finset.sum_le_sum; intro i _
          apply (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum _)
          intro j _; rw [abs_mul,abs_mul]
          exact mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
       _ = _ := by rw [Fintype.sum_mul_sum,Finset.sum_mul]; simp only [Finset.sum_mul]

def stepPoly (k : ℕ) := let p := (2*k-1)+(2*k-1); (8*((p+1:ℕ):ℝ))^(p+1)
def stepFactor (k : ℕ) := 4*boxPrice k^2*(2*(2*k-1):ℕ)*stepPoly k

theorem one_poly {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) :
    (1+x)^n ≤ (8*(n:ℝ))^n*exp (x/8) := by
  have n0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have y := add_one_le_exp (x/(8*n))
  have bound : 1+x ≤ 8*n*exp (x/(8*n)) := by
    have q := mul_le_mul_of_nonneg_left y (show 0 ≤ 8*(n:ℝ) by positivity)
    rw [mul_add,show (8*(n:ℝ))*(x/(8*n))=x by field_simp] at q
    linarith only [q,n1]
  apply (pow_le_pow_left₀ (by linarith) bound n).trans_eq
  rw [mul_pow,←Real.exp_nat_mul]
  congr 2
  field_simp

theorem point_step_bound {k S N : ℕ} (D : ScoreDesign k S) (P : ReturnRows.Table) (E : Bool → Expansion (Fin (2*k+1))) (u : Input 1)
    (hp : P.mass ≤ exp N) (hE : ∀ r, (E r).mass ≤ exp (spaceCost k*N))
    (hs : ∀ z, 0 ≤ z → |D.span z| ≤ exp (-z))
    {θ rw tw rr tr : ℝ} (hθ : 0 < θ) (hsmall : 16384*(2*k-1:ℕ)*θ ≤ 1)
    (rw0 : 0 ≤ rw) (rw1 : rw ≤ tw) (rr0 : 0 ≤ rr) (rr1 : rr ≤ tr) :
    |wiresBoxPair D P E θ u rw tw rr tr-momentBoxPair D P E u rw tw rr tr| ≤
      (stepFactor k*θ*exp ((1+2*spaceCost k)*N))*spanEnvelope 0 (tw-rw)*spanEnvelope 0 (tr-rr) := by
  let dw := tw-rw; let dr := tr-rr; let Δ := dw+dr
  let m := 2*k-1
  let p := m+m
  have dw0 : 0 ≤ dw := sub_nonneg.mpr rw1
  have dr0 : 0 ≤ dr := sub_nonneg.mpr rr1
  have d0 : 0 ≤ Δ := add_nonneg dw0 dr0
  let W i := Wires.ofRow D.depth_pos ((E false).field i)
  let V i := Wires.ofRow D.depth_pos ((E true).field i)
  have q := pair_sum_bound (E false).weight (E true).weight (fun i => (W i).value u rw tw) (fun i => (W i).replacedValue θ u rw tw)
     (fun j => (V j).value u rr tr) (fun j => (V j).replacedValue θ u rr tr) (fun i j => (W i).pair_error (V j) u rw1 rr1 hθ)
  let err := 4*((p:ℝ)*θ*(1+Δ)^(p+1)*exp (p*θ*Δ))
  have err0 : 0 ≤ err := by dsimp only [err]; positivity
  have masses : (E false).mass*(E true).mass ≤ exp (2*spaceCost k*N) := by
    apply (mul_le_mul (hE false) (hE true) (Finset.sum_nonneg fun _ _ => abs_nonneg _) (exp_pos _).le).trans_eq
    rw [←exp_add]; congr 1; ring
  have arm := q.trans (mul_le_mul_of_nonneg_right masses err0)
  have scale : |armValue D.depth_pos (E false) θ u rw tw*armValue D.depth_pos (E true) θ u rr tr-
      momentArm D.depth_pos (E false) u rw tw*momentArm D.depth_pos (E true) u rr tr| ≤ boxPrice k^2*(exp (2*spaceCost k*N)*err) := by
    simp only [armValue,momentArm,mul_mul_mul_comm (boxPrice k) _ (boxPrice k),←mul_sub,←sq,abs_mul,abs_of_nonneg (sq_nonneg (boxPrice k))]
    exact mul_le_mul_of_nonneg_left arm (sq_nonneg (boxPrice k))
  have raw := P.bound u (ends rw rr) (ends tw tr) (fun b => by cases b <;> assumption) (fun b => by cases b <;> assumption)
  have rb : |P.eval u (ends rw rr) (ends tw tr)| ≤ exp (N+Δ/8192) :=
    (raw.trans (mul_le_mul_of_nonneg_right hp (exp_pos _).le)).trans_eq (exp_add ..).symm
  have cb : |spanCoeff D P u rw tw rr tr| ≤ exp (-Δ+N+Δ/8192) := by
    simp only [spanCoeff,abs_mul]
    apply (mul_le_mul (mul_le_mul (hs dw dw0) (hs dr dr0) (abs_nonneg _) (exp_pos _).le) rb (abs_nonneg _) (mul_nonneg (exp_pos _).le (exp_pos _).le)).trans_eq
    rw [←exp_add,←exp_add]; congr 1; dsimp only [Δ]; ring
  have θ8 : (p:ℝ)*θ ≤ 1/8 := by
    change 16384*(m:ℝ)*θ ≤ 1 at hsmall
    dsimp only [p]; push_cast
    linarith only [hsmall]
  have pol := one_poly d0 (hn:=Nat.succ_pos p)
  have combo : -Δ+(N:ℝ)+Δ/8192+2*spaceCost k*N+Δ/8+(p:ℝ)*θ*Δ ≤ (1+2*spaceCost k)*N-Δ/2 := by
    linarith only [mul_le_mul_of_nonneg_right θ8 d0,d0]
  rw [wiresBoxPair,momentBoxPair,mul_assoc,mul_assoc,←mul_sub,abs_mul]
  apply (mul_le_mul cb scale (abs_nonneg _) (exp_pos _).le).trans
  dsimp only [err]
  calc
    _ ≤ (4*boxPrice k^2*p*θ)*(8*((p+1:ℕ):ℝ))^(p+1)*
        exp (-Δ+N+Δ/8192+2*spaceCost k*N+Δ/8+p*θ*Δ) := by
      have fp := mul_le_mul_of_nonneg_left pol (show 0 ≤ exp (-Δ+N+Δ/8192)*boxPrice k^2*exp (2*spaceCost k*N)*4*(p:ℝ)*θ*exp (p*θ*Δ) by positivity)
      simp only [Nat.succ_eq_add_one,pow_succ,Nat.cast_add,Nat.cast_one,exp_add] at fp ⊢
      convert fp using 1 <;> ring
    _ ≤ (4*boxPrice k^2*p*θ)*(8*((p+1:ℕ):ℝ))^(p+1)*exp ((1+2*spaceCost k)*N-Δ/2) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr combo) (by positivity)
    _ = _ := by
      rw [show (1+2*spaceCost k)*(N:ℝ)-Δ/2=(1+2*spaceCost k)*N+(-dw/2)+(-dr/2) by dsimp only [Δ]; ring,exp_add,exp_add]
      simp only [spanEnvelope,pow_zero,one_mul,stepFactor,stepPoly,p,m,Δ,dw,dr,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      ring

end PredictiveMemory.CubicExperiment.PhaseGate
