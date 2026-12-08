import PredictiveMemory.BUpperCellRemainder

/-! Chronological expansion of the actual normalized ensemble, on a short
cell with arbitrary measurable input, followed by an arbitrary future test. -/
noncomputable section
open Set MeasureTheory Finset Metric
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

def cellState {n : ℕ} (P : Ensemble n 1) (x : Fin P.population → Control n) (u : Input 1)
    (T : ℝ≥0) (s : ℝ) (i : Fin P.population) : Control n :=
  Upper.advance (P.unit i) ⟨⟨(projIcc 0 (T:ℝ) T.2 s).val,(projIcc 0 (T:ℝ) T.2 s).2.1⟩,u⟩ (x i)

theorem cellState_initial {n : ℕ} (P : Ensemble n 1) (x : Fin P.population → Control n) (u : Input 1)
    (T : ℝ≥0) : cellState P x u T 0 = x := by
  funext i
  apply Subtype.ext
  change (P.unit i).trajectory _ _ u (projIcc 0 (T:ℝ) T.2 0) = _
  simp [NormalizedUnit.initial]

theorem cellState_speed {n : ℕ} (P : Ensemble n 1) (x : Fin P.population → Control n) (u : Input 1)
    (T : ℝ≥0) (s : ℝ) (i : Fin P.population) : dist (cellState P x u T s i).val (x i).val ≤ 40*T := by
  let U := P.unit i
  let X := U.trajectory (x i).val (x i).2 u
  have hk (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) : X s ∈ cube n :=
    U.invariant _ _ ⟨s,hs.1⟩ (by dsimp only [X]; rw [U.initial]; exact (x i).2) (U.solves _ _ _ _)
  have e := (Upper.path_lipschitz U (U.solves (x i).val (x i).2 u T) hk).dist_le_mul (x:=((projIcc 0 (T:ℝ) T.2 s).val)) (projIcc 0 (T:ℝ) T.2 s).2 (y:=0) (left_mem_Icc.mpr T.2)
  change dist (X (projIcc 0 (T:ℝ) T.2 s)) (x i).val ≤ _
  have h₀ : X 0 = (x i).val := U.initial ..
  change dist (X _) (X 0) ≤ _ at e
  simp only [h₀,Real.dist_eq,sub_zero,abs_of_nonneg (projIcc 0 (T:ℝ) T.2 s).2.1] at e
  apply e.trans
  norm_num
  linarith only [(projIcc 0 (T:ℝ) T.2 s).2.2]

theorem pulseRange_le_quarter (n : ℕ) : pulseRange n ≤ 1/4 := by
  unfold pulseRange
  apply (div_le_self (cellRadius_pos n).le (by linarith [Nat.cast_nonneg (α:=ℝ) n])).trans
  exact (min_le_right _ _).trans (by norm_num)

theorem jointWord_path_continuous {n : ℕ} (P : Ensemble n 1) (x : Fin P.population → Control n) (u : Input 1)
    (T : ℝ≥0) (hshort : 40*(T:ℝ) ≤ pulseRange n/8) (g : Fin P.population → Upper.CState n → ℂ)
    (hg : ∀ i, DifferentiableOn ℂ (g i) (ball (Upper.complexify (x i).val) (pulseRange n)))
    (hb : ∀ i z, z ∈ ball (Upper.complexify (x i).val) (pulseRange n) → ‖g i z‖ ≤ 20)
    (w : List (Fin 2)) : Continuous (fun s => jointWord P g w (cellState P x u T s)) := by
  apply continuous_finset_sum
  intro i _
  let U := P.unit i
  let X := U.trajectory (x i).val (x i).2 u
  let Y (s : ℝ) := Upper.complexify (cellState P x u T s i).val
  have e := (suffix_chart U (x i) (pulseRange_pos _) (pulseRange_le_quarter _) (g i) (hg i) (hb i) w).choose_spec.1
  have hX : ContinuousOn X (Icc (0:ℝ) T) := Replay.solves_continuousOn (U.solves _ _ _ T)
  have hY : Continuous Y := (LowerPulse.complexify n).continuous.comp
    ((continuousOn_iff_continuous_restrict.mp hX).comp continuous_projIcc)
  refine continuous_const.mul (Complex.continuous_re.comp (e.continuousOn.comp_continuous hY (fun s => ?_)))
  rw [mem_ball,Upper.complexify_dist]
  linarith only [cellState_speed P x u T s i,hshort,pulseRange_pos n]

theorem branchSum_combination {N : ℕ} (p : Fin N → ℝ) (F : Fin N → List (Fin 3) → ℝ)
    (k : ℕ) (v : List (Fin 3)) :
    branchSum (fun w => ∑ i, p i*F i w) k v = ∑ i, p i*branchSum (F i) k v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    simp only [branchSum,ih,Finset.mul_sum]
    rw [Finset.sum_comm]

/-- A single collection of analytic charts works for all observation times in
the cell and all orders. It is centred at actual entry states. -/
theorem joint_physical_expansion {n : ℕ} (P : Ensemble n 1) (x : Fin P.population → Control n)
    (τ : Observation 1) :
    ∃ g : Fin P.population → Upper.CState n → ℂ,
      (∀ i, DifferentiableOn ℂ (g i) (ball (Upper.complexify (x i).val) (pulseRange n))) ∧
      (∀ i z, z ∈ ball (Upper.complexify (x i).val) (pulseRange n) → ‖g i z‖ ≤ 20) ∧
      (∀ i (z : Control n), dist z.val (x i).val < pulseRange n →
        g i (Upper.complexify z.val) = (unitTest (P.unit i) z τ:ℂ)) ∧
      ∀ (u : Input 1) (T : ℝ≥0), 40*(T:ℝ) ≤ pulseRange n/8 → ∀ q : ℕ, ∀ t ∈ Icc (0:ℝ) T, jointTest P (cellState P x u T t) τ =
        (∑ k ∈ range q, branchSum (fun w => (wordSign w*jointWord P g (physicalWord w) x) *
          wordMoment (inputRep u) (fun _ => 1) 0 w t) k []) +
        branchSum (fun w => wordMoment (inputRep u)
          (fun s => wordSign w*jointWord P g (physicalWord w) (cellState P x u T s)) 0 w t) q [] := by
  choose g hg hb hreal using fun i => local_future_test (P.unit i) (x i) τ.1 τ.2
  refine ⟨g,hg,hb,hreal,fun u T hshort q t ht => ?_⟩
  let Y := cellState P x u T
  let V := fun i w s => (Upper.wordOp (P.unit i) (physicalWord w) (g i) (Upper.complexify (Y s i).val)).re
  let G := fun i w s => wordSign w * V i w s
  let low := fun i w => G i w 0 * wordMoment (inputRep u) (fun _ => 1) 0 w t
  let rem := fun i w => wordMoment (inputRep u) (G i w) 0 w t
  have he (i : Fin P.population) : unitTest (P.unit i) (Y t i) τ =
      (∑ k ∈ range q, branchSum (low i) k [])+branchSum (rem i) q [] := by
    let U := P.unit i
    let X := U.trajectory (x i).val (x i).2 u
    have hk (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) : X s ∈ cube n :=
      U.invariant _ _ ⟨s,hs.1⟩ (by dsimp only [X]; rw [U.initial]; exact (x i).2) (U.solves _ _ _ _)
    have hX (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) : (Y s i).val = X s := by
      change X (projIcc 0 (T:ℝ) T.2 s) = X s
      exact congrArg (fun r : Icc (0:ℝ) T => X r.val) (projIcc_of_mem T.2 hs)
    have hloc s : dist (Y s i).val (x i).val ≤ pulseRange n/8 := (cellState_speed P x u T s i).trans hshort
    have h := physical_word_expansion U (x i) (pulseRange_pos n) (pulseRange_le_quarter n) (g i) (hg i) (hb i)
      (U.solves _ _ _ T) hk (fun s hs => by rw [mem_ball,Upper.complexify_dist]; change dist (X s) _ < _; rw [← hX s hs]; linarith only [hloc s,pulseRange_pos n]) q t ht
    have hv := congrArg Complex.re (hreal i (Y t i) (by linarith only [hloc t,pulseRange_pos n]))
    change (g i (Upper.complexify (Y t i).val)).re = unitTest (P.unit i) (Y t i) τ at hv
    rw [←hv,hX t ht]
    exact h
  have hc (i : Fin P.population) (w : List (Fin 3)) : Continuous (G i w) := by
    let U := P.unit i
    let X := U.trajectory (x i).val (x i).2 u
    have hX : ContinuousOn X (Icc (0:ℝ) T) := Replay.solves_continuousOn (U.solves _ _ _ T)
    have hY : Continuous (fun s => Upper.complexify (Y s i).val) := (LowerPulse.complexify n).continuous.comp
      ((continuousOn_iff_continuous_restrict.mp hX).comp continuous_projIcc)
    apply continuous_const.mul
    apply Complex.continuous_re.comp
    apply (suffix_chart U (x i) (pulseRange_pos n) (pulseRange_le_quarter n) (g i) (hg i) (hb i) (physicalWord w)).choose_spec.1.continuousOn.comp_continuous hY
    intro s
    rw [mem_ball,Upper.complexify_dist]
    linarith only [cellState_speed P x u T s i,hshort,pulseRange_pos n]
  have lowEq w : wordSign w*jointWord P g (physicalWord w) x * wordMoment (inputRep u) (fun _ => 1) 0 w t =
      ∑ i, P.weight i * low i w := by
    simp only [jointWord,Finset.mul_sum,Finset.sum_mul,low,G,V,Y,cellState_initial]
    exact Finset.sum_congr rfl fun i _ => by ring
  have remEq w : wordMoment (inputRep u) (fun s => wordSign w * jointWord P g (physicalWord w) (Y s)) 0 w t =
      ∑ i, P.weight i*rem i w := by
    have e : (fun s => wordSign w * jointWord P g (physicalWord w) (Y s)) = fun s => ∑ i, P.weight i*G i w s := by
      funext s
      simp only [jointWord,Finset.mul_sum,G,V]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e,wordMoment_sum (inputRep u) (fun i s => P.weight i*G i w s) (fun i s l => ((hc i w).intervalIntegrable s l).const_mul _)]
    simp only [wordMoment_scale,rem]
  change ∑ i, P.weight i * unitTest (P.unit i) (Y t i) τ = _
  simp_rw [he,lowEq]
  change _ = _ + branchSum (fun w => wordMoment (inputRep u) (fun s => wordSign w * jointWord P g (physicalWord w) (Y s)) 0 w t) q []
  simp_rw [remEq,branchSum_combination]
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]

end PredictiveMemory.Cubic
