import PredictiveMemory.CubicPhysicalBoxes
import PredictiveMemory.CubicPhysicalComparison

noncomputable section
open Set Real MeasureTheory Finset
namespace PredictiveMemory.CubicExperiment.PhaseGate
open BPhysical ScoreDesign Separated
variable {a c A : ℝ} {s : Scales a} {N S k : ℕ}

def signedFlow (u : Input 1) (x : ArmTimes k) :=
  ∏ q : Fin (2*k+1), if q.val < 2*k then 2*velocity u (x q) else 1

theorem ideal_arm (D : ScoreDesign s.k S) (u : Input 1) (l : Fin S) (lane : ℝ) (x : ArmTimes s.k) :
    D.armMarked u l lane x = |D.span (duration x)| * spatial D u l lane x *
        (signedFlow u x*terminalMark u (finish x)) := by
  have eq (q : Fin (2*s.k+1)) (j : Fin s.k) :
      position u (x q)-(position u (atLabel x (2*j.val))+velocity u (atLabel x (2*j.val))-
        velocity u (atLabel x (2*j.val+1)))-(D.center l (j.val+1) q-D.marker l j)=offset D u l x (j.val+1) q := by
    unfold offset anchor; ring
  simp only [armMarked,arm,label,spatial,duration,finish,start,Fintype.prod_prod_type_right,Fin.prod_univ_succ (n:=s.k),
    ideal,Fin.val_zero,Fin.val_succ,Nat.mul_zero,Nat.zero_le,if_true,offset,anchor,sub_zero,
    velocityBells,signedFlow,prod_mul_distrib] at *
  simp_rw [eq]
  ring

theorem flow_bound (u : Input 1) (x : ArmTimes k) (hx : x ∈ armEvents k) :
    |signedFlow u x*terminalMark u (finish x)| ≤ 2^(2*k+1)*10 := by
  have n (i) := hx.1.trans (hx.2 i).1
  have finish₀ : 0 ≤ finish x := hx.1.trans (sub_nonneg.mp (duration_nonneg hx))
  rw [abs_mul,signedFlow,abs_prod]
  apply mul_le_mul _ (abs_mark u _ finish₀) (abs_nonneg _) (by positivity)
  calc _ ≤ ∏ _ : Fin (2*k+1),(2:ℝ) := by
          apply prod_le_prod (fun _ _ => abs_nonneg _); intro i _
          split
          · obtain ⟨h₁,h₂⟩ := address_bounds u (n i)
            rw [abs_le] at h₁ h₂
            unfold velocity; rw [abs_le]; constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
          · norm_num
       _ = _ := by simp

def boxPrice (k : ℕ) := (8:ℝ)^(2*k)*36

theorem row_integral (hk : 0 < k) (field : Fin (2*k+1) → TubeFunction 2 1)
    (u : Input 1) {b t : ℝ} (hb : 0 ≤ b) (hbt : b ≤ t) :
    (∫ p in Set.Icc (fun _ : Fin (2*k-1) => b) (fun _ => t),
      let x := buildArm k hk b t p
      (∏ i,(field i).val (addresses u (x i))) * (signedFlow u x*terminalMark u t)) =
       boxPrice k*(Wires.ofRow hk field).value u b t := by
  let W := Wires.ofRow hk field
  let m := 2*k-1
  let B := Set.Icc (fun _ : Fin m => b) (fun _ => t)
  have szt : m+1=2*k := by dsimp [m]; omega
  have ad (q : ℝ) (h : 0 ≤ q) (f : TubeFunction 2 1) :
      f.val (addresses u q) = readField f u q := by simp [readField,nonnegativeAddress,max_eq_left h]
  have fact (p : Endpoint.Internal m) (hp : p ∈ B) :
      let x := buildArm k hk b t p
      (∏ i,(field i).val (addresses u (x i))) * (signedFlow u x*terminalMark u t) =
        (boxPrice k*(readField W.enter u b*W.endValue u t)) * (∏ i,readField (W.inner i) u (p i)) := by
    let x := buildArm k hk b t p
    obtain ⟨hz,ht,hp'⟩ := build_edges hk b t p
    have pi (i) := hb.trans (hp.1 i)
    have b0 := flow_eval u hb
    have bi (i) := flow_eval u (pi i)
    have bt := mark_eval u (hb.trans hbt)
    have price : boxPrice k=8*8^m*36 := by rw [boxPrice,← szt,pow_succ]; ring
    have nonlast (i) : (face k hk i).val < 2*k := by dsimp [face]; omega
    have hflow : signedFlow u x = (8*readField flowField u b) * (8^m*∏ i, readField flowField u (p i)) := by
      unfold signedFlow
      rw [split_labels hk]
      simp only [Fin.val_zero,show 0 < 2*k by omega,if_true,nonlast,Fin.val_last,lt_irrefl,if_false,mul_one]
      change 2*velocity u (buildArm k hk b t p 0)*(∏ i,2*velocity u (buildArm k hk b t p (face k hk i)))=_
      simp only [hz,hp',← b0,← bi,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,m]
    change (∏ i,(field i).val (addresses u (x i))) * (signedFlow u x*terminalMark u t)=_
    rw [split_labels hk,hflow]
    simp only [x,hz,hp',ht]
    simp only [ad _ hb,ad _ (hb.trans hbt),ad _ (pi _),← bt,price]
    change _ = _ * (readField (productField (field 0) flowField) u b *
      (readField (productField (field (Fin.last (2*k))) markField) u t+
        Bilinear.signal u t*readField (productField (field (Fin.last (2*k))) markInput) u t)) *
        (∏ i,readField (productField (field (face k hk i)) flowField) u (p i))
    have mul (f g : TubeFunction 2 1) (z) : readField (productField f g) u z=readField f u z*readField g u z := rfl
    simp only [mul,prod_mul_distrib]; ring
  rw [setIntegral_congr_fun measurableSet_Icc fact,integral_const_mul,box_product hbt]
  unfold Wires.value Wires.moment
  change _=boxPrice k*(readField W.enter u b*(∏ i, ∫ q in b..t,readField (W.inner i) u q)*W.endValue u t)
  ring

end PredictiveMemory.CubicExperiment.PhaseGate
