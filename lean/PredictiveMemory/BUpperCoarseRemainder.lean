import PredictiveMemory.BUpperJointExpansion

/-! Frozen coarse physical prefixes carry a start distribution under the
very same admissible measurable program. All post-prefix pulse observations
are genuine tests of each starting history. -/
noncomputable section
open Set MeasureTheory Finset Metric Real
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

def cellPrefix (u : Input 1) (T : ℝ≥0) (s : ℝ) : Upper.Block 1 :=
  ⟨⟨(projIcc 0 (T:ℝ) T.2 s).val,(projIcc 0 (T:ℝ) T.2 s).2.1⟩,u⟩

theorem jointTest_prefix {n : ℕ} (P : Ensemble n 1) (x : Fin P.population → Control n)
    (u : Input 1) (T : ℝ≥0) (s : ℝ) (τ : Observation 1) :
    jointTest P x (prependObservation (cellPrefix u T s) τ) = jointTest P (cellState P x u T s) τ := by
  simp only [jointTest,unitTest_prepend]
  rfl

theorem jointTest_state_distance {n : ℕ} (P : Ensemble n 1) (x y : Fin P.population → Control n)
    {d : ℝ} (hd : 0 ≤ d) (hx : ∀ i, dist (x i).val (y i).val ≤ d) (τ : Observation 1) :
    |jointTest P x τ - jointTest P y τ| ≤ 160*(sqrt n*d) := by
  let blk : Upper.Block 1 := ⟨τ.2,τ.1⟩
  apply Upper.mean_readout_error P (fun i => Upper.advance (P.unit i) blk (x i)) (fun i => Upper.advance (P.unit i) blk (y i))
  intro i
  apply (Upper.advance_contracts _ _ _ _).trans
  apply (mul_le_of_le_one_left (sqrt_nonneg _) (exp_le_one_iff.mpr (by
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr τ.2.2) (by norm_num)))).trans
  apply Upper.coord_to_euclidean hd
  intro j
  exact (dist_le_pi_dist _ _ j).trans (hx i)

theorem cellState_lipschitz {n : ℕ} (P : Ensemble n 1) (x : Fin P.population → Control n)
    (u : Input 1) (T : ℝ≥0) (s t : ℝ) (i : Fin P.population) :
    dist (cellState P x u T s i).val (cellState P x u T t i).val ≤ 40*dist s t := by
  let U := P.unit i
  let X := U.trajectory (x i).val (x i).2 u
  let clipTime := projIcc 0 (T:ℝ) T.2
  have hk (r : ℝ) (hr : r ∈ Icc (0:ℝ) T) : X r ∈ cube n :=
    U.invariant _ _ ⟨r,hr.1⟩ (by dsimp [X]; rw [U.initial]; exact (x i).2) (U.solves _ _ _ _)
  have e := (Upper.path_lipschitz U (U.solves (x i).val (x i).2 u T) hk).dist_le_mul
    (x:=(clipTime s).val) (clipTime s).2 (y:=(clipTime t).val) (clipTime t).2
  have hp : dist (clipTime s).val (clipTime t).val ≤ dist s t := by simpa only [one_mul,NNReal.coe_one] using (LipschitzWith.projIcc T.2).dist_le_mul s t
  apply e.trans
  norm_num
  linarith only [hp]

/-- For a fixed word and program every actual sampled terminal test is
uniformly Lipschitz in the physical prefix time, including after clamping.
This also applies to arbitrary mixtures at a fixed ensemble state. -/
theorem PulseBank.coarse_query_lipschitz {n : ℕ} (A : PulseBank) (P : Ensemble n 1)
    (x : Fin P.population → Control n) (u : Input 1) (T : ℝ≥0) (w : List (Fin 2)) (τ : Observation 1) :
    LipschitzWith ⟨A.mass w * (6400*sqrt n),by positivity [A.mass_nonneg w]⟩
      (fun s => A.query w (jointTest P (cellState P x u T s)) τ) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  apply (A.query_distance w τ _ _ (fun ξ =>
    jointTest_state_distance P _ _ (mul_nonneg (by norm_num : (0:ℝ) ≤ 40) dist_nonneg)
      (cellState_lipschitz P x u T s t) ξ)).trans_eq
  change _ = (A.mass w * (6400*sqrt n))*dist s t
  ring

def coarseProbe {n N : ℕ} (A : PulseBank) (P : Ensemble n 1) (z : Fin N → Fin P.population → Control n)
    (p : State N) (u : Input 1) (T : ℝ≥0) (w : List (Fin 2)) (τ : Observation 1) (s : ℝ) : ℝ :=
  atomRead p (fun i => A.query w (jointTest P (cellState P (z i) u T s)) τ)

theorem coarseProbe_continuous {n N : ℕ} (A : PulseBank) (P : Ensemble n 1)
    (z : Fin N → Fin P.population → Control n) (p : State N) (u : Input 1) (T : ℝ≥0) (w : List (Fin 2)) (τ : Observation 1) :
    Continuous (coarseProbe A P z p u T w τ) := by
  unfold coarseProbe atomRead
  apply continuous_finset_sum
  intro i _
  exact continuous_const.mul (A.coarse_query_lipschitz P (z i) u T w τ).continuous

/-- One word of the reconstructed coarse remainder. Its start compression
error is multiplied by simplex volume and labelled pulse mass exactly once. -/
theorem coarse_word_remainder {n q N : ℕ} {A : PulseBank} {δ E E₀ : ℝ}
    (rule : PhysicalWordRule n q A δ) (hδ : 0 ≤ δ) (hE : 0 ≤ E) (hE₀ : 0 ≤ E₀)
    (P : Ensemble n 1) (x : Fin P.population → Control n) (τ : Observation 1)
    (g : Fin P.population → Upper.CState n → ℂ)
    (hg : ∀ i, DifferentiableOn ℂ (g i) (ball (Upper.complexify (x i).val) (pulseRange n)))
    (hb : ∀ i z, z ∈ ball (Upper.complexify (x i).val) (pulseRange n) → ‖g i z‖ ≤ 20)
    (hreal : ∀ i (z : Control n), dist z.val (x i).val < pulseRange n →
      g i (Upper.complexify z.val) = (unitTest (P.unit i) z τ : ℂ))
    (u : Input 1) (T : ℝ≥0) (hshort : 40*(T:ℝ) ≤ pulseRange n/8) (w : List (Fin 3))
    (hw : w.length ≤ q) (hw' : w ≠ []) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T)
    (z : Fin N → Fin P.population → Control n) (p decoded : State N)
    (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i=1)
    (hd : ∀ i, 0 < p i → ∀ ξ, |jointTest P x ξ - jointTest P (z i) ξ| ≤ E)
    (hdec : ∀ ξ, |atomRead p (fun i => jointTest P (z i) ξ) -
      atomRead decoded (fun i => jointTest P (z i) ξ)| ≤ E₀) :
    |wordMoment (inputRep u) (fun s => wordSign w * jointWord P g (physicalWord w) (cellState P x u T s)) 0 w t -
      wordSign w * wordMoment (inputRep u) (coarseProbe A P z decoded u T (physicalWord w) τ) 0 w t| ≤
      (T:ℝ)^w.length*(δ + A.mass (physicalWord w)*(E+E₀)) := by
  let W := physicalWord w
  have hne s i := (cellState_speed P x u T s i).trans hshort
  have he (s : ℝ) : |jointWord P g W (cellState P x u T s) - coarseProbe A P z decoded u T W τ s| ≤ δ + A.mass W*(E+E₀) := by
    let node := fun i => jointTest P (cellState P (z i) u T s)
    have h := measured_word_estimate rule P x _ τ g hg hb hreal (hne s) W (by simpa [W,physicalWord] using hw) p node hn hs
      (fun i hi ξ => by simpa only [node,←jointTest_prefix] using hd i hi (prependObservation (cellPrefix u T s) ξ))
    have hc := query_read_error A W τ p decoded node (E:=E₀) (fun ξ => by
      simpa only [node,←jointTest_prefix] using hdec (prependObservation (cellPrefix u T s) ξ))
    apply (abs_sub_le _ (atomRead p (fun i => A.query W (node i) τ)) _).trans
    exact (add_le_add h hc).trans_eq (by ring)
  rw [wordMoment_scale,←mul_sub,abs_mul,abs_wordSign,one_mul]
  apply wordMoment_distance (inputRep u) _ _ (jointWord_path_continuous P x u T hshort g hg hb W).intervalIntegrable
    (coarseProbe_continuous A P z decoded u T W τ).intervalIntegrable T.2
    (add_nonneg hδ (mul_nonneg (A.mass_nonneg W) (add_nonneg hE hE₀))) (fun s _ => he s) w t (by simpa) (.inl hw')

end PredictiveMemory.Cubic
