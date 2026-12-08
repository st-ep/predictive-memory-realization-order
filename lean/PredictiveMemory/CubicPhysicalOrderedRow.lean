import PredictiveMemory.CubicInstalledRow
import PredictiveMemory.BExperimentPhysicalOrdered

noncomputable section
open Set Real Filter MeasureTheory Finset
namespace PredictiveMemory.CubicExperiment.PhaseGate
open BPhysical BPhysical.LeafError ScoreDesign

def plain (f : BoxError) (t : ℝ) := value (fun _ => 1) (fun _ => 1) f t

theorem plain_eq (f : BoxError) (t : ℝ) : plain f t =
    ∫ d in (0:ℝ)..t, ∫ c in (0:ℝ)..d, ∫ b in (0:ℝ)..c, ∫ a in (0:ℝ)..b, f a b c d := by
  simp [plain,LeafError.value,LeafError.read,LeafError.delay,LeafError.write]

theorem plain_reweight (κ K : ℝ → ℝ) (f : BoxError) (t : ℝ) :
    value κ K f t = plain (fun a b c d => κ (t-d)*(K (c-b)*f a b c d)) t := by
  simp only [plain_eq,intervalIntegral.integral_const_mul,LeafError.value,LeafError.read,LeafError.delay,LeafError.write]

theorem plain_scale (c : ℝ) (f : BoxError) (t : ℝ) :
    plain (fun a b r d => c*f a b r d) t=c*plain f t := by
  simp only [plain_eq,intervalIntegral.integral_const_mul]

def pole (z : ℝ → ℝ) (s t : ℝ) := exp (∫ q in s..t,z q)

def insertion (f z : ℝ → ℝ) (s t : ℝ) := pole z s t*f s

theorem four_plain (a f : Fin 4 → ℝ → ℝ) (t : ℝ) :
    fourOrdered a f t=plain (fun rw tw rr tr => insertion (f 3) (a 3) tr t *
      (insertion (f 2) (a 2) rr tr*(insertion (f 1) (a 1) tw rr*insertion (f 0) (a 0) rw tw))) t := by
  simp only [fourOrdered,orderedIntegral,plain_eq,insertion,pole,mul_one,intervalIntegral.integral_const_mul,mul_assoc]

def Wires.sample {m : ℕ} (W : Wires m) (θ : ℝ) (b : Mask m) (u : Input 1) (s t : ℝ) :=
  readField W.enter u s*W.endValue u t*exp (selectedMoment W θ b u s t)

theorem Wires.sample_sum {m : ℕ} (W : Wires m) (θ : ℝ) (u : Input 1) (s t : ℝ) :
    W.replacedValue θ u s t=∑ b : Mask m,maskWeight θ b*W.sample θ b u s t := by
  rw [Wires.replacedValue,difference_expansion,mul_sum,sum_mul]
  apply sum_congr rfl; intro b _
  dsimp only [Wires.sample,selectedMoment]; ring

def rowKernel {m : ℕ} (R : ReturnRow) (w v : Wires m) (θ : ℝ) (bW bR : Mask m) (rates : Fin 4 → ℝ)
    (u : Input 1) (t : ℝ) : BoxError := fun a b c d =>
  exp (-(rates 3)*(t-d))*(exp (-(rates 1)*(c-b))*(exp (-(rates 0)*(b-a))*exp (-(rates 2)*(d-c))*
  R.multiplier u (ends a c) (ends b d)*w.sample θ bW u a b*v.sample θ bR u c d))

theorem installed_term {m : ℕ} (R : ReturnRow) (w v : Wires m) (θ : ℝ) (bW bR : Mask m) (hθ hcap)
    (rates : Fin 4 → ℝ) (hrates : ∀ i,rates i ∈ Set.Icc 1 2) (u : Input 1) {t : ℝ} (ht : 0 ≤ t) :
    let C := installed R w v θ bW bR hθ hcap rates hrates
    C.term u t/(1/8192)^4=plain (rowKernel R w v θ bW bR rates u t) t := by
  let C := installed R w v θ bW bR hθ hcap rates hrates
  let X := C.sourcePrefix u
  let z := C.poles X
  let g := C.insertions X u
  have src4 (q) : firstCoords (by decide : 4 ≤ 8) (X q)=R.state u q := by ext1 i; fin_cases i <;> rfl
  have src2 (q) : firstCoords (by decide : 2 ≤ 8) (X q)=addresses u q := by ext1 i; fin_cases i <;> rfl
  have z0 (q) : z 0 q= -rates 0+(installedMod R false w θ bW hθ hcap).val (R.state u q)/8192 := by rw [← src4]; rfl
  have z1 (q) : z 1 q= -rates 1 := rfl
  have z2 (q) : z 2 q= -rates 2+(installedMod R true v θ bR hθ hcap).val (R.state u q)/8192 := by rw [← src4]; rfl
  have z3 (q) : z 3 q= -rates 3 := rfl
  have g0 (q) (hq : 0 ≤ q) : g 0 q=readField w.enter u q/8192 := by
    rw [readField,nonnegativeAddress,max_eq_left hq,← src2]; rfl
  have g2 (q) (hq : 0 ≤ q) : g 2 q=readField v.enter u q/8192 := by
    rw [readField,nonnegativeAddress,max_eq_left hq,← src2]; rfl
  have g1 (q) (hq : 0 ≤ q) : g 1 q=w.endValue u q/8192 := by
    simp only [Wires.endValue,readField,nonnegativeAddress,max_eq_left hq,← src2]; rfl
  have g3 (q) (hq : 0 ≤ q) : g 3 q=v.endValue u q/8192 := by
    simp only [Wires.endValue,readField,nonnegativeAddress,max_eq_left hq,← src2]; rfl
  change fourOrdered z g t/(1/8192)^4=_
  rw [four_plain,div_eq_inv_mul,← plain_scale]
  apply value_congr _ _ _ _ ht
  intro a b c d ha hab hbc hcd hdt
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hd := hc.trans hcd
  unfold insertion pole
  simp only [z0,z1,z2,z3,g0 a ha,g1 b hb,g2 c hc,g3 d hd,intervalIntegral.integral_const,smul_eq_mul]
  rw [pole_factor R C false w θ bW hθ hcap (rates 0) u ha hab,pole_factor R C true v θ bR hθ hcap (rates 2) u hc hcd]
  simp only [rowKernel,ReturnRow.multiplier,ReturnModulation.multiplier,ends,if_true,if_false,Bool.false_eq_true,Wires.sample,exp_add]
  ring

end PredictiveMemory.CubicExperiment.PhaseGate
