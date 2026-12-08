import PredictiveMemory.CubicSeparatedPolynomials
import PredictiveMemory.CubicPhysicalSpatial
import PredictiveMemory.BPhysicalAddress

noncomputable section
open Set Real Finset
namespace PredictiveMemory.CubicExperiment.PhaseGate
open BPhysical ScoreDesign Separated

def positionField : TubeFunction 2 6 :=
  (((TubeFunction.coord 0).scaled 2).add ((TubeFunction.coord 1).scaled (-1))).widen (by norm_num)
def velocityField : TubeFunction 2 4 :=
  ((TubeFunction.coord 1).add ((TubeFunction.coord 0).scaled (-1))).widen (by norm_num)

theorem position_eval (u : Input 1) (t : ℝ) : positionField.val (addresses u t)=position u t := by
  change 2*firstAddress u t + -1*secondAddress u t = _
  unfold position; ring

theorem velocity_eval (u : Input 1) (t : ℝ) : velocityField.val (addresses u t)=velocity u t := by
  change secondAddress u t + -1*firstAddress u t = _
  unfold velocity; ring

def affinePoint (h : Bool) : TubeFunction 2 7 :=
  (positionField.add (velocityField.scaled (if h then tilt else 0))).widen
    (by split <;> norm_num [tilt])

theorem affine_eval (u : Input 1) (t : ℝ) (h : Bool) : (affinePoint h).val (addresses u t)=point u h t := by
  change positionField.val _+_*velocityField.val _=_
  rw [position_eval,velocity_eval]; rfl

variable {k S : ℕ}
abbrev States (k : ℕ) := Fin (2*k+1) → State 2

def stateDisp (h : Bool) (q : Fin (2*k+1)) (x : States k) :=
  (affinePoint h).val (x (idx (2*k) le_rfl))-(affinePoint h).val (x q)

theorem stateDisp_rep (h : Bool) (q : Fin (2*k+1)) : Represents (stateDisp h q) 14 := by
  have b (i : Fin (2*k+1)) := at_label (affinePoint h) (by norm_num) i
  have H := Separated.add (b (idx (2*k) le_rfl)) (scale (-1) (b q))
  change Represents (fun x => (affinePoint h).val (x (idx (2*k) le_rfl))-(affinePoint h).val (x q)) 14
  norm_num [sub_eq_add_neg] at H ⊢
  exact H

def gateArgs (j : Fin k) (q : Fin (2*k+1)) (x : States k) : Fin 5 → ℝ :=
  ![stateDisp false q x,stateDisp false (idx (2*j.val) (by omega)) x,
    stateDisp false (idx (2*j.val+1) (by omega)) x,stateDisp true (idx (2*j.val) (by omega)) x,
    stateDisp true (idx (2*j.val+1) (by omega)) x]

theorem gateArgs_rep (j : Fin k) (q : Fin (2*k+1)) (i : Fin 5) :
    Represents (fun x => gateArgs j q x i) 14 := by fin_cases i <;> exact stateDisp_rep _ _

theorem gateArgs_eval (u : Input 1) (x : ArmTimes k) (j : Fin k) (q : Fin (2*k+1)) :
    gateArgs j q (fun i => addresses u (x i))=atGate u x j q := by
  funext i
  simp only [atGate,at_idx x (2*k) le_rfl,at_idx x (2*j.val) (by omega),at_idx x (2*j.val+1) (by omega)]
  fin_cases i <;> simp [gateArgs,arguments,stateDisp,disp,affine_eval]

variable {a c A : ℝ} {s : Scales a} {N : ℕ}

def retainedState (D : ScoreDesign k S) (l : Fin S) (lane : ℝ) (x : States k) :=
  ∏ q, D.bell ((velocityField.val (x q)-lane)/D.velocityWidth)*
    D.bell ((positionField.val (x q)-D.center l 0 q)/D.width 0)

def polynomialState (F : Table s c A N) (D : ScoreDesign s.k S) (l : Fin S) (lane : ℝ) (x : States s.k) :=
  retainedState D l lane x * ∏ i : Fin s.k × Fin (2*s.k+1), if 2*(i.1.val+1) ≤ i.2.val then
      (F.formula i.1).eval (shift D l i.1 i.2) (gateArgs i.1 i.2 x) else 1

theorem polynomial_state_eval (F : Table s c A N) (D : ScoreDesign s.k S) (u : Input 1) (l : Fin S) (lane : ℝ) (x : ArmTimes s.k) :
    polynomialState F D l lane (fun i => addresses u (x i)) = polynomial F D u l lane x := by
  simp only [polynomial_eq,polynomialState,retainedState,retained,velocityBells,prod_mul_distrib,
    position_eval,velocity_eval,gateArgs_eval]

def gateConstant : ℝ := log 2+5*log 2+5*(log 2+log (32*exp 1*14))
def spaceCost (k : ℕ) := 5*(2*k+1:ℕ)+(k*(2*k+1):ℕ)*gateConstant

theorem separated_state {c : ℝ} {F : Table s c A N} (D : ScoreDesign s.k S) (l : Fin S) (lane : ℝ)
    (hc : 0 < c) (small : ∑ j ∈ range (N^3), SpatialBell.radius c s.β₀ j ≤ 1/4)
    (bell : D.bell=SpatialBell.value c s.β₀ (N^3)) (n1 : 1 ≤ N)
    (root : D.width 0=(N:ℝ)⁻¹) (vel : (N:ℝ)⁻¹ ≤ D.velocityWidth) :
    Represents (polynomialState F D l lane) (exp (spaceCost s.k*N)) := by
  have np : 0 < (N:ℝ) := by exact_mod_cast n1
  have n1' : 1 ≤ (N:ℝ) := by exact_mod_cast n1
  have p0 := D.width_pos 0 (Nat.zero_le _)
  let wp := exp (6/(2*D.width 0))
  let wv := exp (4/(2*D.velocityWidth))
  let label := fun (j : Fin (2*s.k+1)) (x : States s.k) =>
    D.bell ((velocityField.val (x j)-lane)/D.velocityWidth)*D.bell ((positionField.val (x j)-D.center l 0 j)/D.width 0)
  have lab (j : Fin (2*s.k+1)) : Represents (label j) (exp (5*(N:ℝ))) := by
    let pos := SpatialBell.field hc (N^3) small positionField (D.center l 0 j) p0
    let v := SpatialBell.field hc (N^3) small velocityField lane D.velocityWidth_pos
    have rp := at_label pos (exp_pos _) j
    have rv := at_label v (exp_pos _) j
    have hh : Represents (label j) (wv*wp) := by rw [show label j=(fun x => v.val (x j)*pos.val (x j)) by ext x; simp only [label,bell]; rfl]; exact Separated.product rv rp
    apply hh.mono
    rw [show wv*wp=exp (4/(2*D.velocityWidth)+6/(2*D.width 0)) by rw [exp_add]]
    apply exp_le_exp.mpr
    have lo := (inv_le_iff_one_le_mul₀ np).mp vel
    have hp : 4/(2*D.velocityWidth) ≤ 2*(N:ℝ) := (div_le_iff₀ (by positivity [D.velocityWidth_pos])).mpr (by nlinarith only [lo])
    rw [root,show 6/(2*(N:ℝ)⁻¹)=3*N by field_simp; ring]; linarith
  let G := 2*(2^5*(2*(32*exp 1*14)^N)^5)
  have G1 : (1:ℝ) ≤ G := by
    have ce : 1 ≤ 32*exp 1*14 := by linarith only [one_le_exp (by norm_num : (0:ℝ) ≤ 1)]
    have p := one_le_pow₀ ce (n:=N)
    dsimp only [G]; nlinarith only [one_le_pow₀ (by linarith only [p] : 1 ≤ 2*(32*exp 1*14)^N) (n:=5)]
  have bound : G ≤ exp (gateConstant*N) := by
    have base : 0 < 32*exp 1*14 := by positivity
    have id : G=exp (log 2+5*log 2+5*(log 2+N*log (32*exp 1*14))) := by
      dsimp only [G]
      simp only [exp_add,show exp (5*log 2)=(exp (log 2))^5 from exp_nat_mul _ 5,
        show exp (5*(log 2+N*log (32*exp 1*14)))=(exp (log 2+N*log (32*exp 1*14)))^5 from exp_nat_mul _ 5,
        exp_nat_mul,exp_log base,exp_log (by norm_num : (0:ℝ)<2)]
      ring
    rw [id]; apply exp_le_exp.mpr
    unfold gateConstant
    nlinarith only [mul_le_mul_of_nonneg_right n1' (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  let row := fun (i : Fin s.k × Fin (2*s.k+1)) (x : States s.k) => if 2*(i.1.val+1) ≤ i.2.val then
      (F.formula i.1).eval (shift D l i.1 i.2) (gateArgs i.1 i.2 x) else 1
  have one (i) : Represents (row i) (exp (gateConstant*N)) := by
    apply Represents.mono (V:=exp _) (W:=G) ?_ bound
    dsimp only [row]; split
    · apply Separated.formula (B:=14) _ _ _ (by norm_num) (gateArgs_rep i.1 i.2) n1 _ (F.bounded i.1)
      intro j t
      have d := F.degree i.1 j t
      have de : s.dStar ≤ 1 := by linarith only [s.degree_lt,s.span.2.2.2.2.2]
      have e : (N:ℝ)^s.dStar ≤ (N:ℝ) := by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le n1' de
      exact_mod_cast d.trans e
    · simpa using (constant (ι:=Fin (2*s.k+1)) 1).mono (by simpa using G1)
  have p := Separated.product (finite_product univ label _ (fun i _ => lab i))
    (finite_product univ row _ (fun i _ => one i))
  change Represents (polynomialState F D l lane) _ at p
  apply p.mono
  simp only [prod_const,card_univ,Fintype.card_fin,Fintype.card_prod,← exp_nat_mul,← exp_add]
  apply exp_le_exp.mpr
  unfold spaceCost; push_cast; ring_nf; rfl

end PredictiveMemory.CubicExperiment.PhaseGate
