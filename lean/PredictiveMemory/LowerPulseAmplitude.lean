import PredictiveMemory.LowerPulseProgram
import PredictiveMemory.LowerPulseRadius

/-! Fixed-switch amplitude schedules are a single Volterra equation on a finite
product of continuous path spaces. Its norm bound depends only on total elapsed
time, including when the number of reserved slots is large. -/

noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology NNReal
namespace PredictiveMemory.LowerPulse

abbrev SchedulePath (n j : ℕ) := Fin j → PathState n

def slotPrimitive (n : ℕ) {j : ℕ} (i k : Fin j) : SchedulePath n j →L[ℂ] PathState n :=
  let J := (integratePath n).comp (ContinuousLinearMap.proj k)
  if k < i then ((constantPath n).comp (terminal n)).comp J else if k=i then J else 0

def scheduleIntegral (n : ℕ) {j : ℕ} (τ : Fin j → ℝ≥0) : SchedulePath n j →L[ℂ] SchedulePath n j :=
  ContinuousLinearMap.pi fun i => ∑ k, ((τ k : ℝ) : ℂ) • slotPrimitive n i k

theorem slotPrimitive_norm {n j : ℕ} (i k : Fin j) (v : SchedulePath n j) : ‖slotPrimitive n i k v‖ ≤ ‖v‖ := by
  dsimp only [slotPrimitive]
  have h := (integratePath_norm (v k)).trans (norm_le_pi_norm v k)
  split_ifs
  · exact (constantPath_norm _).trans ((terminal_norm _).trans h)
  · exact h
  · simp

theorem scheduleIntegral_norm {n j : ℕ} (τ : Fin j → ℝ≥0) (v : SchedulePath n j) :
    ‖scheduleIntegral n τ v‖ ≤ (∑ k, (τ k : ℝ))*‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2; intro i
  change ‖(∑ k, ((τ k : ℝ):ℂ) • slotPrimitive n i k) v‖ ≤ _
  rw [ContinuousLinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum; intro k _
  rw [ContinuousLinearMap.smul_apply,norm_smul]
  have ht : ‖((τ k : ℝ) : ℂ)‖ = (τ k : ℝ) := Complex.norm_of_nonneg (τ k).2
  rw [ht]
  exact mul_le_mul_of_nonneg_left (slotPrimitive_norm i k v) (τ k).2

def scheduleVelocity {n j : ℕ} (A B : Fin j → Fin n → MvPolynomial (Fin n) ℝ)
    (p : (Fin j → ℂ) × SchedulePath n j) : SchedulePath n j :=
  fun i => pathField (A i) (p.2 i) + p.1 i • pathField (B i) (p.2 i)

theorem scheduleVelocity_analytic {n j : ℕ} (A B : Fin j → Fin n → MvPolynomial (Fin n) ℝ)
    (p : (Fin j → ℂ) × SchedulePath n j) : AnalyticAt ℂ (scheduleVelocity A B) p := by
  apply analyticAt_pi_iff.mpr; intro i
  have hx := ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin j => PathState n) i).analyticAt p.2).comp
    (f:=Prod.snd) (analyticAt_snd (p:=p))
  have hu := ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin j => ℂ) i).analyticAt p.1).comp
    (f:=Prod.fst) (analyticAt_fst (p:=p))
  exact ((pathField_analytic (A i) _).comp hx).add (hu.smul ((pathField_analytic (B i) _).comp hx))

def physicalVelocity {n j : ℕ} (A B : Fin j → Fin n → MvPolynomial (Fin n) ℝ)
    (u : Fin j → ℂ) (i : Fin j) (x : Fin n → ℂ) : Fin n → ℂ :=
  fieldValue (A i) x + u i • fieldValue (B i) x

theorem velocity_value {n j : ℕ} (A B : Fin j → Fin n → MvPolynomial (Fin n) ℝ)
    (p : (Fin j → ℂ) × SchedulePath n j) (i : Fin j) (t : PulseTime) :
    pathValue (scheduleVelocity A B p i) t = physicalVelocity A B p.1 i (pathValue (p.2 i) t) := by
  ext l
  change pathField (A i) (p.2 i) l t + p.1 i * pathField (B i) (p.2 i) l t = _
  rw [pathField_apply,pathField_apply]
  rfl

theorem schedule_norm_iff {n j : ℕ} (v : SchedulePath n j) {C : ℝ} (hC : 0 ≤ C) :
    ‖v‖ ≤ C ↔ ∀ i t, ‖pathValue (v i) t‖ ≤ C := by
  constructor
  · intro h i t; exact (norm_pathValue _ _).trans ((norm_le_pi_norm v i).trans h)
  · intro h
    apply (pi_norm_le_iff_of_nonneg hC).2; intro i
    apply (pi_norm_le_iff_of_nonneg hC).2; intro l
    apply (ContinuousMap.norm_le _ hC).2; intro t
    exact (norm_le_pi_norm (pathValue (v i) t) l).trans (h i t)

/-- The actual schedule remains jointly analytic in its slot amplitudes on the
prescribed complex ball. The output equality is the pathwise Volterra ODE with
fixed durations. T is the sum of all slot durations, not their number. -/
theorem analytic_amplitude_schedule {n j : ℕ} (A B : Fin j → Fin n → MvPolynomial (Fin n) ℝ)
    (τ : Fin j → ℝ≥0) (x : Fin n → ℂ) {r ρ M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    {L : ℝ≥0} (hsize : ‖x‖ + (∑ i, (τ i:ℝ))*M < r) (hsmall : (∑ i, (τ i:ℝ))*L ≤ 1/2)
    (hb : ∀ u : Fin j → ℂ, ‖u‖ < ρ → ∀ i y, ‖y‖ ≤ r → ‖physicalVelocity A B u i y‖ ≤ M)
    (hlip : ∀ u : Fin j → ℂ, ‖u‖ < ρ → ∀ i, LipschitzOnWith L (physicalVelocity A B u i) (closedBall 0 r)) :
    ∃ Y : (Fin j → ℂ) → SchedulePath n j, AnalyticOnNhd ℂ Y (ball 0 ρ) ∧
      ∀ u, ‖u‖ < ρ → ‖Y u‖ < r ∧
        Y u = (fun _ => constantPath n x) + scheduleIntegral n τ (scheduleVelocity A B (u,Y u)) := by
  let T := ∑ i, (τ i:ℝ)
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => (τ i).2
  let p₀ : SchedulePath n j := fun _ => constantPath n x
  let F := fun z : (Fin j → ℂ) × SchedulePath n j => p₀ + scheduleIntegral n τ (scheduleVelocity A B z)
  have hbase : ‖p₀‖ ≤ ‖x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => constantPath_norm _
  have bound (u : Fin j → ℂ) (hu : ‖u‖ < ρ) (v : SchedulePath n j) (hv : ‖v‖ ≤ r) :
      ‖scheduleVelocity A B (u,v)‖ ≤ M := by
    rw [schedule_norm_iff _ hM]
    intro i t
    rw [velocity_value]
    exact hb u hu i _ ((schedule_norm_iff _ hr.le).mp hv i t)
  have contract (u : Fin j → ℂ) (hu : ‖u‖ < ρ) :
      LipschitzOnWith (1/2 : ℝ≥0) (fun v => F (u,v)) (closedBall 0 r) := by
    apply LipschitzOnWith.of_dist_le_mul; intro y hy z hz
    have h' : ‖scheduleVelocity A B (u,y) - scheduleVelocity A B (u,z)‖ ≤ (L:ℝ)*‖y-z‖ := by
      rw [schedule_norm_iff _ (by positivity)]; intro i t
      change ‖pathValue (scheduleVelocity A B (u,y) i) t - pathValue (scheduleVelocity A B (u,z) i) t‖ ≤ _
      rw [velocity_value,velocity_value]
      have H := (hlip u hu i).dist_le_mul (pathValue (y i) t)
        (mem_closedBall_zero_iff.mpr ((schedule_norm_iff _ hr.le).mp (mem_closedBall_zero_iff.mp hy) i t)) (pathValue (z i) t)
        (mem_closedBall_zero_iff.mpr ((schedule_norm_iff _ hr.le).mp (mem_closedBall_zero_iff.mp hz) i t))
      rw [dist_eq_norm,dist_eq_norm] at H
      exact H.trans (mul_le_mul_of_nonneg_left ((norm_pathValue ((y-z) i) t).trans (norm_le_pi_norm (y-z) i)) L.coe_nonneg)
    dsimp only [F]
    rw [dist_eq_norm,add_sub_add_left_eq_sub,← (scheduleIntegral n τ).map_sub,dist_eq_norm]
    calc
      _ ≤ T*((L:ℝ)*‖y-z‖) := (scheduleIntegral_norm _ _).trans (mul_le_mul_of_nonneg_left h' hT)
      _ ≤ (1/2:ℝ)*‖y-z‖ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
      _ = _ := by norm_num
  obtain ⟨Y,hY,hfix⟩ := analytic_picard (W:=ball (0 : Fin j → ℂ) ρ) isOpen_ball F hr
    (show (1/2:ℝ≥0)<1 by norm_num) (fun p hp v hv => by
      apply mem_ball_zero_iff.mpr
      exact (norm_add_le _ _).trans_lt ((add_le_add hbase ((scheduleIntegral_norm _ _).trans
        (mul_le_mul_of_nonneg_left (bound _ (mem_ball_zero_iff.mp hp) _ (mem_closedBall_zero_iff.mp hv)) hT))).trans_lt hsize))
    (fun p hp => contract p (mem_ball_zero_iff.mp hp))
    (fun p _ v _ => analyticAt_const.add (((scheduleIntegral n τ).analyticAt _).comp (scheduleVelocity_analytic A B (p,v))))
  refine ⟨Y,hY,fun u hu => ?_⟩
  obtain ⟨hv,he⟩ := hfix u (mem_ball_zero_iff.mpr hu)
  exact ⟨mem_ball_zero_iff.mp hv,he.symm⟩
end PredictiveMemory.LowerPulse
