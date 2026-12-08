import PredictiveMemory.CubicPhaseGate
import PredictiveMemory.BPhysicalReturnGeometry
import PredictiveMemory.BExperimentBankCoreTimes
import PredictiveMemory.BPhysicalDisplacements
import PredictiveMemory.CubicScoreMass

/-! Five individual displacements to the same terminal label suffice for a
higher gate. The short-span and negative-part bounds apply to actual
measurable-input trajectories and tolerate arbitrary ordering of r,z,q. -/
noncomputable section
open Set Real
namespace PredictiveMemory.CubicExperiment.PhaseGate
open ScoreDesign

def tilt : ℝ := 1/1000
def weights : Fin 5 → ℝ := ![-1,1-1/tilt,1/tilt,1/tilt,-(1/tilt)]
def point (u : Input 1) (h : Bool) (t : ℝ) : ℝ :=
  position u t + (if h then tilt else 0)*velocity u t
def disp (u : Input 1) (h : Bool) (t q : ℝ) := point u h t-point u h q
def arguments (u : Input 1) (t q r z : ℝ) : Fin 5 → ℝ :=
  ![disp u false t q,disp u false t r,disp u false t z,disp u true t r,disp u true t z]

theorem argument_eq (u : Input 1) (t q r z : ℝ) :
    (∑ i, weights i*arguments u t q r z i) = position u q-(position u r+velocity u r-velocity u z) := by
  simp [weights,arguments,disp,point,tilt,Fin.sum_univ_succ]; ring

theorem weights_bound (i : Fin 5) : |weights i| ≤ 1000 := by fin_cases i <;> norm_num [weights,tilt]

theorem point_bound (u : Input 1) (h : Bool) {t : ℝ} (ht : 0 ≤ t) : |point u h t| ≤ 2 := by
  obtain ⟨h1,h2⟩ := address_bounds u ht
  rw [abs_le] at h1 h2
  cases h <;> simp only [point,Bool.false_eq_true,if_false,if_true,zero_mul,add_zero,position,velocity,tilt] <;>
    rw [abs_le] <;> constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]

theorem disp_bound (u : Input 1) (h : Bool) {t q : ℝ} (ht : 0 ≤ t) (hq : 0 ≤ q) :
    |disp u h t q| ≤ 4 := (abs_sub ..).trans (by linarith only [point_bound u h ht,point_bound u h hq])

/-- Starting in the velocity lane makes both coordinates used in the phase
monotone through the whole short span. Their displacements are comparable. -/
theorem disp_short (u : Input 1) {R t q : ℝ} (hR : 0 ≤ R) (ht : t-R ≤ 1/1000)
    (hq : q ∈ Icc R t) (speed : 3/100 ≤ velocity u R) (h : Bool) :
    0 ≤ disp u h t q ∧ disp u h t q ≤ 2*(position u t-position u q) := by
  have m := BPhysical.ReturnGeometry.move u hq.2 (c:=1/50) (fun z hz =>
    BPhysical.ReturnGeometry.speed u hR (hR.trans (hq.1.trans hz.1))
      (δ:=1/1000) (by linarith only [speed]) (abs_le.mpr ⟨by linarith [hq.1,hz.1],by linarith [hz.2]⟩))
  have lip := velocity_lipschitz u (hR.trans hq.1) (hR.trans (hq.1.trans hq.2))
  rw [abs_of_nonneg (sub_nonneg.mpr hq.2),abs_le] at lip
  cases h <;> simp only [disp,point,Bool.false_eq_true,if_false,if_true,zero_mul,add_zero,tilt] <;>
    constructor <;> linarith only [m,lip.1,lip.2,hq.2]

def posError (u : Input 1) (q center : ℝ) := |position u q-center|
def velError (u : Input 1) (q lane : ℝ) := |velocity u q-lane|

theorem disp_negative (u : Input 1) (h : Bool) {cq ct : ℝ} (hc : cq ≤ ct) (t q lane : ℝ) :
    max 0 (-(disp u h t q)) ≤ posError u q cq+posError u t ct+
      tilt*(velError u q lane+velError u t lane) := by
  have p := BPhysical.negative_part_displacement (sq:=position u q) (st:=position u t) (vq:=velocity u q)
    (vt:=velocity u t) (v:=lane) hc (c := if h then tilt else 0) (by cases h <;> norm_num [tilt])
  cases h <;> simp only [disp,point,Bool.false_eq_true,if_false,if_true,zero_mul,add_zero,neg_sub,posError,velError] at *
  · apply p.trans; exact le_add_of_nonneg_right (mul_nonneg (by norm_num [tilt]) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  · exact p

/-- Within one generation every assigned center differs from its marker
by at most 20 T w. This also identifies the root order used to pay for
every negative displacement. -/
theorem center_interval {k S : ℕ} {D : ScoreDesign k S} {l : Fin S} {T : ℝ}
    (g : TreeGeometry D l T) (hT : 0 ≤ T) {j : ℕ} (hj : j < k) (q : ℕ) :
    D.center l j q ∈ Icc (D.marker l j) (D.marker l j+20*T*D.width j) := by
  obtain ⟨hb,hd⟩ := g.separated j hj
  have w := mul_nonneg hT (D.width_pos j hj.le).le
  simp only [ScoreDesign.center,if_neg hj.ne]
  split_ifs <;> simp only [hb,hd,mem_Icc] <;> constructor <;> linarith only [w]

theorem short_range {s t q r z xR : ℝ} {u : Input 1}
    (hr : 0 ≤ xR) (ht : t-xR ≤ 1/1000) (hv : 3/100 ≤ velocity u xR)
    (hq : q ∈ Icc xR t) (h₁ : r ∈ Icc xR t) (h₂ : z ∈ Icc xR t)
    (cover : ∀ y ∈ ({q,r,z}:Set ℝ), position u t-position u y ≤ s) :
    ∀ i, arguments u t q r z i ∈ Icc 0 (2*s) := by
  have bound (h : Bool) {y} (hy : y ∈ Icc xR t) (mem : y ∈ ({q,r,z}:Set ℝ)) :=
    (disp_short u hr ht hy hv h).2.trans (mul_le_mul_of_nonneg_left (cover _ mem) (by norm_num : 0 ≤ (2:ℝ)))
  intro i
  fin_cases i
  all_goals first
    | exact ⟨(disp_short u hr ht hq hv _).1,bound _ hq (by simp)⟩
    | exact ⟨(disp_short u hr ht h₁ hv _).1,bound _ h₁ (by simp)⟩
    | exact ⟨(disp_short u hr ht h₂ hv _).1,bound _ h₂ (by simp)⟩

end PredictiveMemory.CubicExperiment.PhaseGate
