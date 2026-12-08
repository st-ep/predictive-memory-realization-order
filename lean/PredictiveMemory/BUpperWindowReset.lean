import PredictiveMemory.BUpperRowTransport

/-! Reset the coarse baseline to the actual rest state of every physical
unit. Identical elapsed durations give exponential forgetting for the entire
positive coarse mixture, including all later future observations. -/
noncomputable section
open Set Finset Real
open scoped NNReal Topology
namespace PredictiveMemory.Cubic.HistoryRow
open PredictiveMemory.Cubic

def pull (m : CoarseMixture) (f : History 1 → ℝ) (c : History 1) : ℝ :=
  ∑ i, m.weight i * f (appendBlock c (m.block i))

theorem push_pull (r : HistoryRow) (m : CoarseMixture) (f : History 1 → ℝ) :
    read (push m r) f = read r (pull m f) := by
  rw [push,read_combine]
  induction r with
  | nil => simp [pushBlock,read]
  | cons a r ih =>
    change ∑ i,m.weight i*(a.1*f (appendBlock a.2 (m.block i))+read (pushBlock (m.block i) r) f) =
      a.1*pull m f a.2+read r (pull m f)
    simp only [mul_add,Finset.sum_add_distrib,ih,pull,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)

def pullMany : List CoarseMixture → (History 1 → ℝ) → History 1 → ℝ
  | [],f => f
  | m::l,f => pull m (pullMany l f)

theorem suffix_pull (r : HistoryRow) (l : List CoarseMixture) (f : History 1 → ℝ) :
    read (pushMany r l) f = read r (pullMany l f) := by
  induction l generalizing r with
  | nil => rfl
  | cons m l ih => exact (ih (push m r)).trans (push_pull r m _)

structure TimedMixture where
  mix : CoarseMixture
  duration : ℝ≥0
  common_duration : ∀ i, (mix.block i).duration=duration

theorem jointTest_euclidean {n : ℕ} (P : Ensemble n 1) (x y : Fin P.population → Control n)
    {η : ℝ} (he : ∀ i, euclideanDist (x i).val (y i).val ≤ η) (τ : Observation 1) :
    |jointTest P x τ-jointTest P y τ| ≤ 160*η := by
  let b : Upper.Block 1 := ⟨τ.2,τ.1⟩
  apply Upper.mean_readout_error P (fun i => Upper.advance (P.unit i) b (x i)) (fun i => Upper.advance (P.unit i) b (y i))
  intro i
  apply (Upper.advance_contracts _ _ _ _).trans
  exact (mul_le_of_le_one_left (sqrt_nonneg _) (exp_le_one_iff.mpr (by exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr τ.2.coe_nonneg) (by norm_num)))).trans (he i)

theorem suffix_fading {n : ℕ} (P : Ensemble n 1) (c c' : History 1) (l : List TimedMixture) {η : ℝ}
    (he : ∀ i, euclideanDist (jointReached P c i).val (jointReached P c' i).val ≤ η) (τ : Observation 1) :
    |pullMany (l.map TimedMixture.mix) (test P τ) c - pullMany (l.map TimedMixture.mix) (test P τ) c'| ≤
      160*η*exp (-((l.map fun m => (m.duration:ℝ)).sum)/2) := by
  induction l generalizing c c' η with
  | nil => simpa [pullMany,←jointTest_reached] using jointTest_euclidean P (jointReached P c) (jointReached P c') he τ
  | cons a l ih =>
    let c₁ (b : History 1) (i : Fin a.mix.N) := appendBlock b (a.mix.block i)
    let D := (l.map fun m => (m.duration:ℝ)).sum
    let F := pullMany (l.map TimedMixture.mix) (test P τ)
    have hentry (i : Fin a.mix.N) (k : Fin P.population) :
        euclideanDist (jointReached P (c₁ c i) k).val (jointReached P (c₁ c' i) k).val ≤
          exp (-(a.duration:ℝ)/2)*η := by
      simp only [c₁,jointReached_append]
      apply (Upper.advance_contracts ..).trans
      rw [a.common_duration]
      exact mul_le_mul_of_nonneg_left (he k) (exp_pos _).le
    have hv (i : Fin a.mix.N) : |F (c₁ c i)-F (c₁ c' i)| ≤ 160*η*exp (-((a.duration:ℝ)+D)/2) := by
      apply (ih _ _ (hentry i)).trans_eq
      rw [show -((a.duration:ℝ)+D)/2 = -(a.duration:ℝ)/2+(-D/2) by ring,exp_add]
      ring
    change |(∑ i,a.mix.weight i * F (c₁ c i)) - ∑ i,a.mix.weight i * F (c₁ c' i)| ≤ _
    rw [←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ i,a.mix.weight i*(160*η*exp (-((a.duration:ℝ)+D)/2)) := by
            apply Finset.sum_le_sum
            intro i _
            rw [←mul_sub,abs_mul,abs_of_nonneg (a.mix.nonneg i)]
            exact mul_le_mul_of_nonneg_left (hv i) (a.mix.nonneg i)
      _ = _ := by simp [←Finset.sum_mul,a.mix.probability,D]

theorem reset_baseline {n : ℕ} (P : Ensemble n 1) (c rest : History 1)
    (hrest : ∀ i, (jointReached P rest i).val=0) (l : List TimedMixture) (τ : Observation 1) :
    |read (pushMany [(1,c)] (l.map TimedMixture.mix)) (test P τ) -
      read (pushMany [(1,rest)] (l.map TimedMixture.mix)) (test P τ)| ≤
      160*sqrt n*exp (-((l.map fun m => (m.duration:ℝ)).sum)/2) := by
  rw [suffix_pull,suffix_pull]
  simp only [read,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,one_mul]
  apply suffix_fading
  intro i
  rw [hrest]
  simpa using Upper.coord_to_euclidean zero_le_one (x:=(jointReached P c i).val) (y:=0)
    (fun j => by simpa using (jointReached P c i).2 j)

end PredictiveMemory.Cubic.HistoryRow
