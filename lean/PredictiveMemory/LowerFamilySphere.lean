import PredictiveMemory.LowerWritable
import PredictiveMemory.LowerPulseObservation
import PredictiveMemory.LowerFamilyRate

noncomputable section
open Set Metric Real
open scoped NNReal
namespace PredictiveMemory.LowerFamily
open LowerPulse

def appendZero {N n : ℕ} (x : WriteSpace N) : WriteSpace (N+n) :=
  WithLp.toLp 2 (Fin.addCases x (fun _ => 0))

theorem norm_appendZero {N n : ℕ} (x : WriteSpace N) : ‖appendZero (n:=n) x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  congr 1
  rw [Fin.sum_univ_add]
  simp [appendZero]

theorem continuous_appendZero {N n : ℕ} : Continuous (appendZero (N:=N) (n:=n)) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simpa using (PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) i)
  · simp [continuous_const]

def sphereOffset {N n : ℕ} {R : ℝ} (hR : 0≤R) (p : Replay.WriteSphere N) :
    closedBall (0 : WriteSpace (N+n)) R :=
  ⟨R • appendZero p.val,by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg hR,norm_appendZero,
      mem_sphere_zero_iff_norm.mp p.property,mul_one]⟩

theorem continuous_sphereOffset {N n : ℕ} {R : ℝ} (hR : 0≤R) :
    Continuous (sphereOffset (N:=N) (n:=n) hR) :=
  ((continuous_const.smul (continuous_appendZero.comp continuous_subtype_val))).subtype_mk _

/-- One common future has an unnormalized output difference at least 2Rκ
whenever physically reachable near-origin endpoints differ only in their
first coordinates, by 2R times a unit vector. -/
def SegmentSeparation (n k : ℕ) (hk : 0<k) (η κ : ℝ) : Prop :=
  ∀ {T : ℝ≥0} (aNeg aPos : Past 1 T) (p : Replay.WriteSphere (N n k)) {R : ℝ}, 0<R →
    (∀ ξ : Units n k, ‖reached (unit hk ξ) aNeg‖ ≤ η ∧ ‖reached (unit hk ξ) aPos‖ ≤ η) →
    (∀ ξ i, reached (unit hk ξ) aPos i - reached (unit hk ξ) aNeg i =
      if i=0 then 2*R*p.val ((Fintype.equivFin _) ξ) else 0) →
    ∃ (v : Input 1) (t : ℝ≥0), 2*R*κ ≤
      |∑ ξ : Units n k, (observe (unit hk ξ) v t ⟨reached (unit hk ξ) aPos,reached_mem _ _⟩ -
        observe (unit hk ξ) v t ⟨reached (unit hk ξ) aNeg,reached_mem _ _⟩)|

theorem sphere_of_ball {n k : ℕ} {hk : 0<k} {R η κ : ℝ} (hR : 0<R)
    (B : WritableBall n k hk R η) (reader : SegmentSeparation n k hk η κ) :
    Nonempty (ObservableSphere (population n k hk) (N n k) (R*κ/(N n k:ℝ))) := by
  let past := fun p : Replay.WriteSphere (N n k) => B.past (sphereOffset hR.le p)
  refine ⟨⟨B.cut,past,?_,?_⟩⟩
  · intro p ε he
    obtain ⟨a,ha,hcont⟩ := B.continuous_past (sphereOffset hR.le p) ε he
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (continuous_sphereOffset (n:=n) hR.le).continuousAt a ha
    exact ⟨δ,hδ,fun q hq => hcont _ (hd hq)⟩
  · intro p
    have hnear (q : Replay.WriteSphere (N n k)) (ξ : Units n k) : ‖reached (unit hk ξ) (past q)‖ ≤ η := by
      dsimp [past]; rw [B.reached]; apply B.near
    have hdiff (ξ : Units n k) (i : Fin (n+1)) :
        reached (unit hk ξ) (past p) i - reached (unit hk ξ) (past (-p)) i =
          if i=0 then 2*R*p.val ((Fintype.equivFin _) ξ) else 0 := by
      dsimp [past]; rw [B.reached,B.reached]
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [jointLocal,firstIndex,sphereOffset,appendZero]; ring
      · simp [jointLocal,transverseIndex,sphereOffset,appendZero]
    obtain ⟨v,t,hv⟩ := reader (past (-p)) (past p) p hR (fun ξ => ⟨hnear _ ξ,hnear _ ξ⟩) hdiff
    refine ⟨v,t,?_⟩
    rw [cutOutput_eq_weighted_future,cutOutput_eq_weighted_future,← Finset.sum_sub_distrib]
    let f (ξ : Units n k) := observe (unit hk ξ) v t ⟨reached (unit hk ξ) (past p),reached_mem (unit hk ξ) _⟩ -
      observe (unit hk ξ) v t ⟨reached (unit hk ξ) (past (-p)),reached_mem (unit hk ξ) _⟩
    have he : ∑ i : Fin (N n k), (N n k:ℝ)⁻¹*f ((Fintype.equivFin _).symm i) =
        (N n k:ℝ)⁻¹*∑ ξ, f ξ := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Fintype.equivFin _).symm _ _ (fun _ => rfl)
    simp only [population,← mul_sub]
    change 2*(R*κ/(N n k:ℝ)) ≤ |∑ i : Fin (N n k), (N n k:ℝ)⁻¹*f ((Fintype.equivFin _).symm i)|
    rw [he,abs_mul,abs_of_nonneg (by positivity)]
    have h := mul_le_mul_of_nonneg_left hv (show 0≤(N n k:ℝ)⁻¹ by positivity)
    convert h using 1; ring
end PredictiveMemory.LowerFamily
