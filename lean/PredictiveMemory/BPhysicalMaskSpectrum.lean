import PredictiveMemory.BPhysicalGevreyFamily
import PredictiveMemory.BPhysicalFourierSquare
import PredictiveMemory.BPhysicalRootDetector

/-! The four functions needed in the two-span test have actual uniformly
weighted Fourier series on every reachable value of their two arguments.
The compact taper only enters the periodic extension. -/
noncomputable section
open Set Real
namespace PredictiveMemory.BPhysical.MaskSpectrum
open Gevrey RootDetector ReturnGeometry

inductive Kind | mass | velocity | marker | phase deriving DecidableEq, Fintype

def atom (p : ℕ) (root : ℝ) (k : Kind) (s v : ℝ) := match k with
  | .mass => (build p root).χ s
  | .velocity => (build p root).χ s*v
  | .marker => (2*v*density p root s)*velocityGate p v
  | .phase => (build p root).step (v/(smoothSafe p s))

def taper (p : ℕ) (t : ℝ) := step p (8*t-1) * step p (7-8*t)
def pull (t : ℝ) := 8*t-4
def coord (t : ℝ) := (t+4)/8
def square (p : ℕ) (root : ℝ) (k : Kind) (x y : ℝ) :=
  taper p x*taper p y*atom p root k (pull x) (pull y)

private structure Line (R : ℝ) where
  root : ℝ
  bounded : |root| ≤ R
  k : Kind
  reverse : Bool
  fixed : ℝ
  atFixed : fixed ∈ Icc (0:ℝ) 1

private def arg {R : ℝ} (first : Bool) (i : Line R) (t : ℝ) :=
  if first = i.reverse then i.fixed else t

private theorem axis_family (R : ℝ) (p : ℕ) (first : Bool) :
    Family (order p) (arg (R:=R) first) :=
  Family.mix _ (Family.constant (1:ℝ) (fun i : Line R => (abs_of_nonneg i.atFixed.1).le.trans i.atFixed.2)) (Family.var _)

private theorem taper_family {ι : Type*} (p : ℕ) {f : ι → ℝ → ℝ} (hf : Family (order p) f) :
    Family (order p) (fun i t => taper p (f i t)) := by
  have hs := zero_le_one.trans (Family.order_one p)
  have h₁ := Family.step_map p ((hf.scale hs 8).shift (-1))
  have h₂ := Family.step_map p ((hf.scale hs (-8)).shift 7)
  convert h₁.mul hs h₂ using 1
  funext i t
  unfold taper
  congr 2 <;> ring

private theorem linear_family (R : ℝ) (p : ℕ) :
    Family (order p) (fun i : Line R => fun t => square p i.root i.k (arg true i t) (arg false i t)) := by
  let X := arg (R:=R) true
  let Y := arg (R:=R) false
  let σ := order p
  have hs := zero_le_one.trans (Family.order_one p)
  have hx := axis_family R p true
  have hy := axis_family R p false
  have hS : Family σ (fun i t => pull (X i t)) := by
    convert (hx.scale hs 8).shift (-4) using 1; funext i t; dsimp [pull,X]; ring
  have hV : Family σ (fun i t => pull (Y i t)) := by
    convert (hy.scale hs 8).shift (-4) using 1; funext i t; dsimp [pull,Y]; ring
  have hl : Family σ (fun i : Line R => fun _t => left i.root) := by
    apply Family.constant (R+|4*rootRadius-halfWidth|)
    intro i
    rw [left,show i.root+4*rootRadius-halfWidth = i.root+(4*rootRadius-halfWidth) by ring]
    exact (abs_add_le ..).trans (by linarith [i.bounded])
  have hχ : Family σ (fun i t => (build p i.root).χ (pull (X i t))) := by
    convert Family.step_map p ((hl.add (hS.scale hs (-1))).scale hs halfWidth⁻¹) using 1
    funext i t; dsimp [build]; congr 1; ring
  have hχv := hχ.mul hs hV
  have hden : Family σ (fun i t => density p i.root (pull (X i t))) := by
    have hd := Family.bump_map p ((hS.add (hl.scale hs (-1))).scale hs (2*halfWidth)⁻¹)
    convert hd.scale hs ((bumpMass p)⁻¹*(2*halfWidth)⁻¹) using 1
    funext i t
    unfold density
    rw [show (pull (X i t)-left i.root)/(2*halfWidth)= (2*halfWidth)⁻¹*(pull (X i t)+ -1*left i.root) by ring]
    ring
  have hgate : Family σ (fun i t => velocityGate p (pull (Y i t))) := by
    convert Family.step_map p ((hV.shift (-2*speedFloor)).scale hs (2*speedFloor)⁻¹) using 1
    funext i t; unfold velocityGate; congr 1; ring
  have hmarker := ((hV.scale hs 2).mul hs hden).mul hs hgate
  have hsafe : Family σ (fun i t => smoothSafe p (pull (X i t))) := by
    let z := massFloor/2
    have h₀ := hS.shift (-z)
    have he := Family.step_map p (h₀.scale hs z⁻¹)
    convert (h₀.mul hs he).shift z using 1
    funext i t
    unfold smoothSafe
    rw [show pull (X i t)-massFloor/2 = -z+pull (X i t) by dsimp [z]; ring]
    change z+_ * step p ((-z+pull (X i t))/z) = z+_ * step p (z⁻¹*(-z+pull (X i t)))
    rw [div_eq_inv_mul]
  have hmin (x : ℝ) : massFloor/2 ≤ smoothSafe p x := by
    unfold smoothSafe
    by_cases h : x ≤ massFloor/2
    · rw [step_zero p (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (half_pos massFloor_pos).le),mul_zero,add_zero]
    · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (step_box p _).1)
  have hi := hsafe.invert (Family.order_one p) (half_pos massFloor_pos) (fun i t => hmin _)
  have hphase : Family σ (fun i t => (build p i.root).step (pull (Y i t)/(smoothSafe p (pull (X i t))))) := by
    convert Family.step_map p (((hV.mul hs hi).shift (-6*speedFloor)).scale hs (2*speedFloor)⁻¹) using 1
    funext i t; dsimp [build]; congr 1; ring
  have hfull := Family.mix (fun i : Line R => i.k = .mass) hχ
    (Family.mix (fun i : Line R => i.k = .velocity) hχv (Family.mix (fun i : Line R => i.k = .marker) hmarker hphase))
  have qall := (((taper_family p hx).mul hs (taper_family p hy)).mul hs hfull)
  convert qall using 1
  funext i t
  obtain ⟨r,hr,k,rev,a,ha⟩ := i
  cases k <;> rfl

private theorem seam {f : ℝ → ℝ} (h₀ : ∀ t, t ≤ 1/8 → f t = 0) (h₁ : ∀ t, 7/8 ≤ t → f t = 0) (n : ℕ) :
    iteratedDeriv n f 1 = iteratedDeriv n f 0 := by
  have hL : f =ᶠ[nhds (0:ℝ)] fun _ => 0 :=
    (eventually_lt_nhds (show (0:ℝ)<1/8 by norm_num)).mono (fun t ht => h₀ t ht.le)
  have hR : f =ᶠ[nhds (1:ℝ)] fun _ => 0 :=
    (eventually_gt_nhds (show (7:ℝ)/8<1 by norm_num)).mono (fun t ht => h₁ t ht.le)
  rw [hL.iteratedDeriv_eq n,hR.iteratedDeriv_eq n,iteratedDeriv_fun_const_zero,iteratedDeriv_fun_const_zero]

private theorem taper_off {p : ℕ} {x : ℝ} (h : x ≤ 1/8 ∨ 7/8 ≤ x) : taper p x = 0 := by
  rcases h with h|h
  · rw [taper,step_zero p (show 8*x-1 ≤ 0 by linarith),zero_mul]
  · rw [taper,step_zero p (show 7-8*x ≤ 0 by linarith),mul_zero]

private theorem squareContinuous (p : ℕ) (x : ℝ) (k : Kind) : Continuous (square p x k).uncurry := by
  have hs := (step_smooth p).continuous
  have hb := (bump_smooth p).continuous
  have hz : Continuous (smoothSafe p) := (build p x).safe_cont
  have hi (t : ℝ) : smoothSafe p t ≠ 0 := ((build p x).safe_pos t).ne'
  cases k <;> unfold Function.uncurry square atom taper pull <;>
    dsimp [build,density,velocityGate] <;> fun_prop (disch := first | exact fun t => hi _ | exact hi _)

theorem derivative_family (R : ℝ) (p : ℕ) : ∃ A ≥ (1:ℝ), ∃ B ≥ (1:ℝ), ∀ root, |root| ≤ R →
    ∀ k, SquareJets (square p root k) A B (order p) := by
  let G := linear_family R p
  obtain ⟨A,hA,B,hB,h⟩ := G.bounds
  refine ⟨A,hA,B,hB,?_⟩
  intro r hr k
  have s₁ (t : ℝ) : square p r k 0 t = square p r k 1 t := by simp [square,taper_off (p:=p) (x:=0) (Or.inl (by norm_num)),taper_off (p:=p) (x:=1) (Or.inr (by norm_num))]
  have s₂ (t : ℝ) : square p r k t 0 = square p r k t 1 := by simp [square,taper_off (p:=p) (x:=0) (Or.inl (by norm_num)),taper_off (p:=p) (x:=1) (Or.inr (by norm_num))]
  refine ⟨squareContinuous p r k,?_,?_,s₁,s₂⟩
  · intro y hy
    let i : Line R := ⟨r,hr,k,false,y,hy⟩
    refine ⟨by simpa [i,arg] using G.smooth i,?_,?_⟩
    · exact seam (fun t ht => by simp [square,taper_off (Or.inl ht)]) (fun t ht => by simp [square,taper_off (Or.inr ht)])
    · intro n t ht; simpa [i,arg] using h i n t ht
  · intro x hx
    let i : Line R := ⟨r,hr,k,true,x,hx⟩
    refine ⟨by simpa [i,arg] using G.smooth i,?_,?_⟩
    · exact seam (fun t ht => by simp [square,taper_off (Or.inl ht)]) (fun t ht => by simp [square,taper_off (Or.inr ht)])
    · intro n t ht; simpa [i,arg] using h i n t ht

def coefficients (p : ℕ) (r : ℝ) (k : Kind) := spectrum (square p r k)

/-- All four actual detector masks have one uniform weighted coefficient
budget, fixed before the root or any argument evaluation. -/
theorem masks (p : ℕ) (R : ℝ) : ∃ c : ℝ, 0 < c ∧ ∃ M : ℝ, ∀ r, |r| ≤ R → ∀ k,
    Summable (fun i : ℤ×ℤ => ‖coefficients p r k i‖*exp (c*(totalFreq i:ℝ)^(order p)⁻¹)) ∧
    (∑' i, ‖coefficients p r k i‖*exp (c*(totalFreq i:ℝ)^(order p)⁻¹)) ≤ M ∧
    ∀ s ∈ Icc (-2:ℝ) 2, ∀ v ∈ Icc (-2:ℝ) 2,
      HasSum (fun i : ℤ×ℤ => coefficients p r k i * wave i.1 (coord s)*wave i.2 (coord v)) (atom p r k s v:ℂ) := by
  obtain ⟨A,hA,B,hB,h⟩ := derivative_family R p
  obtain ⟨c,hc,M,hs⟩ := spectrum_budget (zero_le_one.trans hA) (zero_lt_one.trans_le hB) (Family.order_one p)
  refine ⟨c,hc,M,?_⟩
  intro r hr k; obtain ⟨hs',hb,he⟩ := hs _ (h r hr k)
  refine ⟨hs',hb,?_⟩
  intro s hs v hv
  have coord_in {t : ℝ} (ht : t ∈ Icc (-2:ℝ) 2) : coord t ∈ Ioc (0:ℝ) 1 := by
    unfold coord; constructor <;> linarith [ht.1,ht.2]
  have eq {t : ℝ} (ht : t ∈ Icc (-2:ℝ) 2) : taper p (coord t)=1 := by
    unfold taper coord
    rw [step_one p (by linarith [ht.1]),step_one p (by linarith [ht.2]),one_mul]
  have pull_id (t : ℝ) : pull (coord t)=t := by unfold pull coord; ring
  simpa only [square,eq hs,eq hv,pull_id,one_mul] using he _ (coord_in hs) _ (coord_in hv)

end PredictiveMemory.BPhysical.MaskSpectrum
