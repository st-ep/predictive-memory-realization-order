import PredictiveMemory.LowerPulseReadProgram
import PredictiveMemory.LowerPulseReal
import PredictiveMemory.LowerPulseBoundaries
import PredictiveMemory.LowerFamilyJoint

/-! Analytic endpoints of the actual amplitude-controlled cells, one parameter
per reserve. The complex state and Hessian bounds are independent of the number
of cells and of the number of sign types (before the Euclidean output norm). -/

noncomputable section
open Set Metric Filter MeasureTheory MvPolynomial
open scoped Topology NNReal
namespace PredictiveMemory.LowerFamily
open LowerPulse

def cellDuration {j : ℕ} (cs : List (WriteCell j)) (i : Fin cs.length) : ℝ≥0 := (cs.get i).duration

def cellParams {j : ℕ} (cs : List (WriteCell j)) (a : Fin j → ℂ) (i : Fin cs.length) : ℂ :=
  (cs.get i).source.elim (fun b => (signedAmplitude b : ℂ)) a

theorem cellParams_analytic {j : ℕ} (cs : List (WriteCell j)) (a : Fin j → ℂ) : AnalyticAt ℂ (cellParams cs) a := by
  apply analyticAt_pi_iff.mpr; intro i
  cases h : (cs.get i).source with
  | inl b => simpa only [cellParams,h,Sum.elim_inl] using (analyticAt_const (x:=a) (v:=(signedAmplitude b : ℂ)))
  | inr k => simpa only [cellParams,h,Sum.elim_inr] using
      (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin j => ℂ) k).analyticAt a

theorem cellParams_lt_one {j : ℕ} (cs : List (WriteCell j)) {a : Fin j → ℂ} (ha : ‖a‖ < 1) : ‖cellParams cs a‖ < 1 := by
  apply (pi_norm_lt_iff (by norm_num : (0:ℝ)<1)).mpr; intro i
  cases h : (cs.get i).source with
  | inl b => simp only [cellParams,h,Sum.elim_inl]; cases b <;> norm_num [signedAmplitude,Complex.norm_real]
  | inr k => simpa only [cellParams,h,Sum.elim_inr] using (norm_le_pi_norm a k).trans_lt ha

theorem local_field_bound {n k : ℕ} (hk : 0<k) (ξ : Units n k) (u : ℂ) (hu : ‖u‖ ≤ 1)
    {z : Coord ℂ n} (hz : ‖z‖ ≤ 2) : ‖fieldValue (A n) z + u • fieldValue (B ξ) z‖ ≤ 5 := by
  obtain ⟨hA,hB⟩ := gain_radius hk ξ z hz
  apply (norm_add_le _ _).trans
  rw [norm_smul]
  exact (add_le_add hA (mul_le_mul hu hB (norm_nonneg _) zero_le_one)).trans (by norm_num)

private theorem local_field_lip {n k : ℕ} (hk : 0<k) (ξ : Units n k) (u : ℂ) (hu : ‖u‖ ≤ 1) :
    LipschitzOnWith 10 (fun z => fieldValue (A n) z + u • fieldValue (B ξ) z) (closedBall 0 (1/8:ℝ)) := by
  let F := fun z => fieldValue (A n) z + u • fieldValue (B ξ) z
  have ha (z) : AnalyticAt ℂ F z := (fieldValue_analytic (A n) z).add ((analyticAt_const (v:=u)).smul (fieldValue_analytic (B ξ) z))
  apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜:=ℂ) (fun z _ => (ha z).differentiableAt) _ (convex_closedBall ..)
  intro z hz
  have hb (w : Coord ℂ n) (hw : w∈ball z 1) : ‖F w‖≤5 := by
    apply local_field_bound hk ξ u hu
    rw [mem_ball,dist_eq_norm] at hw
    have h := norm_add_le (w-z) z
    rw [sub_add_cancel] at h
    linarith [mem_closedBall_zero_iff.mp hz]
  have h := Complex.norm_fderiv_le_div_of_mapsTo_ball (f:=F) (R₂:=10)
    (fun w _ => (ha w).differentiableAt.differentiableWithinAt)
    (fun w hw => mem_closedBall.mpr (by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hb w hw,hb z (mem_ball_self (by norm_num))])))
    (by norm_num : (0:ℝ)<1)
  exact_mod_cast h.trans_eq (div_one _)

structure LocalWriter {n k j : ℕ} (ξ : Units n k) (cs : List (WriteCell j)) where
  path : (Fin j → ℂ) → SchedulePath (n+1) cs.length
  analytic : AnalyticOnNhd ℂ path (ball 0 1)
  size : ∀ a, ‖a‖ < 1 → ‖path a‖ < 1/8
  integral : ∀ a, ‖a‖ < 1 → path a = (fun _ => constantPath _ 0) +
    scheduleIntegral _ (cellDuration cs) (scheduleVelocity (fun _ => A n) (fun _ => B ξ) (cellParams cs a,path a))

def localWriter {n k j : ℕ} (hk : 0<k) (ξ : Units n k) (cs : List (WriteCell j))
    (hT : (∑ i, (cellDuration cs i:ℝ)) ≤ 1/100) : LocalWriter ξ cs := by
  have H := analytic_amplitude_schedule (fun _ : Fin cs.length => A n) (fun _ => B ξ) (cellDuration cs)
    (0:Coord ℂ n) (r:=1/8) (ρ:=1) (M:=5) (L:=10) (by norm_num) (by norm_num)
    (by simp only [norm_zero,zero_add]; linarith) (by norm_num; linarith)
    (fun u hu i z hz => local_field_bound hk ξ (u i) ((norm_le_pi_norm u i).trans hu.le) (by linarith))
    (fun u hu i => local_field_lip hk ξ (u i) ((norm_le_pi_norm u i).trans hu.le))
  let P := H.choose
  exact ⟨fun a => P (cellParams cs a),
    fun a ha => (H.choose_spec.1 _ (mem_ball_zero_iff.mpr (cellParams_lt_one cs (mem_ball_zero_iff.mp ha)))).comp
      (f:=cellParams cs) (cellParams_analytic cs a),
    fun a ha => (H.choose_spec.2 _ (cellParams_lt_one cs ha)).1,
    fun a ha => (H.choose_spec.2 _ (cellParams_lt_one cs ha)).2⟩

def scheduleEnd (n : ℕ) : (q : ℕ) → SchedulePath n q →L[ℂ] (Fin n → ℂ)
  | 0 => 0
  | q+1 => (terminal n).comp (ContinuousLinearMap.proj (Fin.last q))

theorem scheduleEnd_norm {n q : ℕ} (v : SchedulePath n q) : ‖scheduleEnd n q v‖ ≤ ‖v‖ := by
  cases q with
  | zero => simp [scheduleEnd]
  | succ q => exact (terminal_norm _).trans (norm_le_pi_norm v _)

def LocalWriter.endpoint {n k j : ℕ} {ξ : Units n k} {cs : List (WriteCell j)} (W : LocalWriter ξ cs)
    (a : Fin j → ℂ) := scheduleEnd _ _ (W.path a)

theorem LocalWriter.endpoint_bound {n k j : ℕ} {ξ : Units n k} {cs : List (WriteCell j)} (W : LocalWriter ξ cs)
    {a : Fin j → ℂ} (ha : ‖a‖<1) : ‖W.endpoint a‖ < 1/8 := (scheduleEnd_norm _).trans_lt (W.size a ha)

def packWriter {n k j : ℕ} {cs : List (WriteCell j)} (W : ∀ ξ : Units n k, LocalWriter ξ cs)
    (a : Fin j → ℂ) : Fin (N n k+n) → ℂ :=
  Fin.addCases (fun i => (W ((Fintype.equivFin _).symm i)).endpoint a 0)
    (fun i => (W (fun _ => true)).endpoint a i.succ)

theorem packWriter_analytic {n k j : ℕ} {cs : List (WriteCell j)} (W : ∀ ξ : Units n k, LocalWriter ξ cs) :
    AnalyticOnNhd ℂ (packWriter W) (ball 0 1) := by
  intro a ha
  have he (ξ : Units n k) (i : Fin (n+1)) : AnalyticAt ℂ (fun a => (W ξ).endpoint a i) a :=
    (((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin (n+1) => ℂ) i).comp (scheduleEnd _ _)).analyticAt _).comp ((W ξ).analytic a ha)
  apply analyticAt_pi_iff.mpr; intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simpa only [packWriter,Fin.addCases_left] using he ((Fintype.equivFin _).symm i) 0
  · simpa only [packWriter,Fin.addCases_right] using he (fun _ => true) i.succ

theorem packWriter_bound {n k j : ℕ} {cs : List (WriteCell j)} (W : ∀ ξ : Units n k, LocalWriter ξ cs)
    {a : Fin j → ℂ} (ha : ‖a‖<1) : ‖packWriter W a‖ ≤ 1/8 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1/8)).mpr; intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simpa only [packWriter,Fin.addCases_left] using (norm_le_pi_norm ((W ((Fintype.equivFin _).symm i)).endpoint a) 0).trans ((W _).endpoint_bound ha).le
  · simpa only [packWriter,Fin.addCases_right] using (norm_le_pi_norm ((W (fun _ => true)).endpoint a) i.succ).trans ((W _).endpoint_bound ha).le

def realWriter {n k j : ℕ} {cs : List (WriteCell j)} (W : ∀ ξ : Units n k, LocalWriter ξ cs)
    (a : EuclideanSpace ℝ (Fin j)) : EuclideanSpace ℝ (Fin (N n k+n)) :=
  realCoordinate _ (packWriter W (embedAmplitude _ a))

theorem realWriter_hessian {n k j : ℕ} {cs : List (WriteCell j)} (W : ∀ ξ : Units n k, LocalWriter ξ cs)
    {a : EuclideanSpace ℝ (Fin j)} (ha : ‖a‖<1/4) :
    DifferentiableAt ℝ (realWriter W) a ∧ DifferentiableAt ℝ (fderiv ℝ (realWriter W)) a ∧
    ‖fderiv ℝ (fderiv ℝ (realWriter W)) a‖ ≤ 4*Real.sqrt (N n k+n) := by
  have h₁ := ((embedAmplitude j).le_opNorm a).trans
    (mul_le_mul_of_nonneg_right (embedAmplitude_norm j) (norm_nonneg _))
  have hh := real_endpoint_hessian (embedAmplitude j) (realCoordinate (N n k+n)) (packWriter W)
    (r:=1) (M:=1/8) (by norm_num) (packWriter_analytic W) (fun _ hb => packWriter_bound W (mem_ball_zero_iff.mp hb))
    (x:=a) (by linarith)
  refine ⟨hh.1,hh.2.1,hh.2.2.trans ?_⟩
  norm_num only [one_pow,div_one,show (32:ℝ)*(1/8)=4 by norm_num]
  have hj := pow_le_pow_left₀ (norm_nonneg _) (embedAmplitude_norm j) 2
  calc
    _ ≤ ‖realCoordinate (N n k+n)‖ * 4 := mul_le_of_le_one_right (by positivity) (by simpa using hj)
    _ ≤ _ := by
      rw [mul_comm (4:ℝ)]
      simpa only [Nat.cast_add] using mul_le_mul_of_nonneg_right (realCoordinate_norm (N n k+n)) (by norm_num : (0:ℝ)≤4)

theorem LocalWriter.endpoint_time {n k j : ℕ} (hk : 0<k) {ξ : Units n k} {cs : List (WriteCell j)} (W : LocalWriter ξ cs)
    {a : Fin j → ℂ} (ha : ‖a‖<1) : ‖W.endpoint a‖ ≤ (∑ i, (cellDuration cs i:ℝ))*5 := by
  let v := scheduleVelocity (fun _ => A n) (fun _ => B ξ) (cellParams cs a,W.path a)
  have hb : ‖v‖≤5 := by
    rw [schedule_norm_iff _ (by norm_num : (0:ℝ)≤5)]; intro i t
    dsimp only [v]; rw [velocity_value]
    apply local_field_bound hk ξ
    · exact (norm_le_pi_norm _ i).trans (cellParams_lt_one cs ha).le
    · exact (norm_pathValue _ _).trans ((norm_le_pi_norm _ i).trans ((W.size a ha).le.trans (by norm_num)))
  have h := W.integral a ha
  have e₀ : (fun _ : Fin cs.length => constantPath (n+1) 0) = 0 := funext (fun _ => map_zero _)
  have h' : W.path a = scheduleIntegral _ (cellDuration cs) v := by simpa only [e₀,zero_add] using h
  exact (scheduleEnd_norm _).trans (h' ▸ (scheduleIntegral_norm _ v).trans
    (mul_le_mul_of_nonneg_left hb (Finset.sum_nonneg fun i _ => (cellDuration cs i).2)))

theorem realWriter_near {n k j : ℕ} (hk : 0<k) {cs : List (WriteCell j)} (W : ∀ ξ : Units n k, LocalWriter ξ cs)
    {a : EuclideanSpace ℝ (Fin j)} (ha : ‖a‖<1) :
    ‖((realWriter W a).ofLp)‖ ≤ (∑ i, (cellDuration cs i:ℝ))*5 := by
  have he : ‖embedAmplitude j a‖ < 1 := ((embedAmplitude _).le_opNorm _).trans_lt (by
    simpa using ((mul_le_mul_of_nonneg_right (embedAmplitude_norm j) (norm_nonneg a)).trans_lt (by simpa using ha)))
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr; intro i
  change |(packWriter W (embedAmplitude j a) i).re| ≤ _
  apply (Complex.abs_re_le_norm _).trans
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [packWriter,Fin.addCases_left] using (norm_le_pi_norm ((W ((Fintype.equivFin _).symm j)).endpoint _) 0).trans ((W _).endpoint_time hk he)
  · simpa only [packWriter,Fin.addCases_right] using (norm_le_pi_norm ((W (fun _ => true)).endpoint _) j.succ).trans ((W _).endpoint_time hk he)

end PredictiveMemory.LowerFamily
