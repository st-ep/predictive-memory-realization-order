import PredictiveMemory.UpperReconstruction
import PredictiveMemory.ExactPredictor
import PredictiveMemory.OrderComparison

/-! Exact simulation for the full audited class. The prescribed paths are
in the cube, where the clamped laws agree with the original laws. -/
noncomputable section
open Set Metric
open scoped NNReal
namespace PredictiveMemory

theorem Upper.project_lipschitz {n : ℕ} : LipschitzWith 1 (@Upper.project n) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,Subtype.dist_eq]
  apply (dist_pi_le_iff dist_nonneg).2
  intro j
  exact (Upper.project_coord x y j).trans (dist_le_pi_dist x y j)

theorem NormalizedUnit.clamped_regular {n m : ℕ} (U : NormalizedUnit n m) :
    LipschitzWith (160 + m*180) (fun p : State n × Control m => U.field (Upper.project p.1).val p.2) := by
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨x,u⟩ ⟨y,v⟩
  let d := dist (x,u) (y,v)
  have hx : dist (Upper.project x).val (Upper.project y).val ≤ d := by
    apply (show dist (Upper.project x) (Upper.project y) ≤ dist x y from by
      simpa using Upper.project_lipschitz.dist_le_mul x y).trans
    exact le_max_left _ _
  have hu : dist u v ≤ d := le_max_right _ _
  have hvar {f : State n → ℝ} (h : HasNormalizedExtension f) :
      |f (Upper.project x).val - f (Upper.project y).val| ≤ 160*d :=
    (Upper.normalized_lipschitz h |>.dist_le_mul _ (Upper.project x).property _ (Upper.project y).property).trans
      (mul_le_mul_of_nonneg_left hx (by norm_num))
  apply (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).2
  intro b
  have hact (j : Fin m) :
      |u.val j*U.actuator j (Upper.project x).val b - v.val j*U.actuator j (Upper.project y).val b| ≤ 180*d := by
    let f := fun z => U.actuator j z b
    have hcoef : |u.val j - v.val j| ≤ d := (dist_le_pi_dist u.val v.val j).trans hu
    have hsum : u.val j*f (Upper.project x).val - v.val j*f (Upper.project y).val =
        u.val j*(f (Upper.project x).val-f (Upper.project y).val) +
        (u.val j-v.val j)*f (Upper.project y).val := by ring
    change |u.val j*f _ - v.val j*f _| ≤ _
    rw [hsum]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    have hb := Upper.normalized_bound (U.actuator_holo j b) (Upper.project y).property
    have h₁ := mul_le_mul (u.property j) (hvar (U.actuator_holo j b)) (abs_nonneg _) zero_le_one
    have h₂ := mul_le_mul hcoef hb (abs_nonneg _) (show 0 ≤ d from dist_nonneg)
    dsimp only [f] at *
    linarith
  change |(_ + _) - (_ + _)| ≤ _
  rw [add_sub_add_comm,← Finset.sum_sub_distrib]
  apply (abs_add_le ..).trans
  have hs := (Finset.abs_sum_le_sum_abs _ (Finset.univ : Finset (Fin m))).trans (Finset.sum_le_sum (fun j _ => hact j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hd := hvar (U.drift_holo b)
  change _ ≤ ((160:ℝ)+(m:ℝ)*180)*d
  linarith

theorem ensemble_exact_online {n m : ℕ} (P : Ensemble n m) :
    OnlineFeasible P 0 (P.population*n) := by
  apply exact_online_of_extension P
    (fun i x u => (P.unit i).field (Upper.project x).val u)
    (fun i x => (P.unit i).readout (Upper.project x).val)
    (fun i => (P.unit i).clamped_regular.locallyLipschitz)
  · intro i
    exact (continuousOn_iff_continuous_restrict.mp (Upper.normalized_lipschitz (P.unit i).readout_holo).continuousOn).comp
      Upper.project_lipschitz.continuous
  · intro i x hx u
    rw [show Upper.project x = ⟨x,hx⟩ from Upper.project_fix ⟨x,hx⟩]
  · intro i x hx
    rw [show Upper.project x = ⟨x,hx⟩ from Upper.project_fix ⟨x,hx⟩]

theorem orders_bounded_by_population {n m : ℕ} (P : Ensemble n m) {ε : ℝ} (hε : 0 ≤ ε) :
    staticOrder P ε ≤ onlineOrder P ε ∧ onlineOrder P ε ≤ ((P.population*n:ℕ):ENat) :=
  ⟨staticOrder_le_onlineOrder P ε,sInf_le ⟨P.population*n,(ensemble_exact_online P).mono hε,rfl⟩⟩

end PredictiveMemory
