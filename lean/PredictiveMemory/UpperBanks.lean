import PredictiveMemory.UpperClock

/-! Continuous recording and damping with explicitly enumerated register
coordinates. All cells see the same input operator. -/
noncomputable section
open Set Metric
open scoped NNReal
namespace PredictiveMemory.Upper

def bankField {J d m : ℕ} (gate erase : ℝ → State J)
    (A : Control m → State d →L[ℝ] State d) (I : State d)
    (t : ℝ) (z : State (J*d)) (u : Control m) : State (J*d) := fun k =>
  let (j,b) := finProdFinEquiv.symm k
  (gate t j • A u (stateBlock j z) - erase t j • (stateBlock j z - I)) b

def bankInit (J : ℕ) {d : ℕ} (I : State d) : State (J*d) :=
  fun k => I (finProdFinEquiv.symm k).2

@[simp] theorem block_bankInit {J d : ℕ} (j : Fin J) (I : State d) :
    stateBlock j (bankInit J I) = I := by ext i; simp [stateBlock,bankInit]

theorem block_bankField {J d m : ℕ} (gate erase : ℝ → State J)
    (A : Control m → State d →L[ℝ] State d) (I : State d)
    (t : ℝ) (z : State (J*d)) (u : Control m) (j : Fin J) :
    stateBlock j (bankField gate erase A I t z u) =
      gate t j • A u (stateBlock j z) - erase t j • (stateBlock j z - I) := by
  ext i; simp [stateBlock,bankField]

private theorem loc_smul {X V : Type*} [PseudoEMetricSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : X → ℝ} {v : X → V} (ha : LocallyLipschitz a) (hv : LocallyLipschitz v) :
    LocallyLipschitz (fun x => a x • v x) :=
  (show ContDiff ℝ 1 (fun p : ℝ × V => p.1 • p.2) from contDiff_smul).locallyLipschitz.comp (ha.prodMk hv)

theorem bank_regular {J d m : ℕ} {gate erase : ℝ → State J}
    {A : Control m → State d →L[ℝ] State d} (I : State d)
    (hg : LocallyLipschitz gate) (he : LocallyLipschitz erase) (ha : LocallyLipschitz A) :
    LocallyLipschitz (fun p : ℝ × State (J*d) × Control m => bankField gate erase A I p.1 p.2.1 p.2.2) := by
  apply locallyLipschitz_fin
  intro k
  let j := (finProdFinEquiv.symm k).1
  let b := (finProdFinEquiv.symm k).2
  let X := ℝ × State (J*d) × Control m
  have hz : LocallyLipschitz (fun p : X => stateBlock j p.2.1) :=
    (block_lipschitz j).locallyLipschitz.comp (LipschitzWith.prod_fst.locallyLipschitz.comp
      LipschitzWith.prod_snd.locallyLipschitz)
  have hop : LocallyLipschitz (fun p : X => A p.2.2) :=
    ha.comp (LipschitzWith.prod_snd.locallyLipschitz.comp LipschitzWith.prod_snd.locallyLipschitz)
  have hh : LocallyLipschitz (fun p : X => (A p.2.2) (stateBlock j p.2.1)) :=
    (show ContDiff ℝ 1 (fun p : (State d →L[ℝ] State d) × State d => p.1 p.2)
      from contDiff_fst.clm_apply contDiff_snd).locallyLipschitz.comp (hop.prodMk hz)
  have coord := (LipschitzWith.eval (α:=fun _ : Fin J => ℝ) j).locallyLipschitz
  exact (LipschitzWith.eval (α:=fun _ : Fin d => ℝ) b).locallyLipschitz.comp
    ((loc_smul ((coord.comp hg).comp LipschitzWith.prod_fst.locallyLipschitz) hh).sub
     (loc_smul ((coord.comp he).comp LipschitzWith.prod_fst.locallyLipschitz) (hz.sub (LocallyLipschitz.const I))))

theorem bank_lipschitz {J d m : ℕ} {gate erase : ℝ → State J}
    {A : Control m → State d →L[ℝ] State d} (I : State d) (K R : ℝ≥0)
    (hg : ∀ t j, |gate t j| ≤ 1) (he : ∀ t j, |erase t j| ≤ R) (ha : ∀ u, ‖A u‖ ≤ K)
    (t : ℝ) (u : Control m) : LipschitzWith (K+R) (fun x => bankField gate erase A I t x u) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).2
  intro k
  let j := (finProdFinEquiv.symm k).1
  let b := (finProdFinEquiv.symm k).2
  let v := stateBlock j x - stateBlock j y
  have hv : ‖v‖ ≤ dist x y := by simpa [v,dist_eq_norm] using (block_lipschitz j).dist_le_mul x y
  have hA := (A u).le_opNorm v
  have hterm : ‖gate t j • A u v - erase t j • v‖ ≤ ((K:ℝ)+R)*dist x y := by
    apply (norm_sub_le ..).trans
    simp only [norm_smul,Real.norm_eq_abs]
    have h1 := mul_le_mul (hg t j) (hA.trans (mul_le_mul (ha u) hv (norm_nonneg _) K.2)) (norm_nonneg _) zero_le_one
    have h2 := mul_le_mul (he t j) hv (norm_nonneg _) R.2
    linarith
  have href := (norm_le_pi_norm (gate t j • A u v - erase t j • v) b).trans hterm
  rw [Real.dist_eq]
  change |(gate t j * (A u (stateBlock j x)) b - erase t j * (stateBlock j x b-I b)) -
      (gate t j * (A u (stateBlock j y)) b - erase t j * (stateBlock j y b-I b))| ≤ _
  simp only [v,map_sub,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs] at href
  convert href using 2; ring

/-- All J cells run concurrently with d coordinates per cell and one clock.
The result includes their differential equations, including partial cells and
idle periods, for the same realized autonomous predictor. -/
theorem bank_realization {J d m : ℕ} {gate erase : ℝ → State J}
    {A : Control m → State d →L[ℝ] State d} (I : State d) (K R : ℝ≥0)
    (hgreg : LocallyLipschitz gate) (hereg : LocallyLipschitz erase) (hareg : LocallyLipschitz A)
    (hg : ∀ t j, |gate t j| ≤ 1) (he : ∀ t j, |erase t j| ≤ R) (ha : ∀ u, ‖A u‖ ≤ K)
    (g : ℝ → State (J*d) → ℝ) (hgout : Continuous fun p : ℝ × State (J*d) => g p.1 p.2) :
    ∃ (Z : Predictor (J*d+1) m) (x : Input m → ℝ → State (J*d)),
      (∀ u, x u 0 = bankInit J I) ∧
      (∀ u T, MeasurableODE.Path (fun s y => bankField gate erase A I s y ((inputRep u).val s))
        (bankInit J I) T (x u)) ∧
      (∀ u t, Z.trajectory u t = Fin.cons t (x u t)) ∧
      (∀ u t, Z.readout (Z.trajectory u t) = g t (x u t)) :=
  clocked_realization _ (bank_regular I hgreg hereg hareg) _ (bank_lipschitz I K R hg he ha) _ g hgout

end PredictiveMemory.Upper
