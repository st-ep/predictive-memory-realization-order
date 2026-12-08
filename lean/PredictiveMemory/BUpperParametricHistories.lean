import PredictiveMemory.BUpperFiniteCorrection
import PredictiveMemory.BUpperRowTransport

/-! Local regularity of fixed lookup laws is measured on physical endpoints.
The topology of a changing history duration never enters a predictor field. -/
noncomputable section
open Set Finset Metric Real
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

abbrev JointCube {n : ℕ} (P : Ensemble n 1) := Fin P.population → Control n

theorem jointTest_lipschitz {n : ℕ} (P : Ensemble n 1) (τ : Observation 1) :
    LipschitzWith ⟨160*sqrt n,by positivity⟩ (fun x : JointCube P => jointTest P x τ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact (jointTest_state_distance P x y dist_nonneg (fun i => dist_le_pi_dist x y i) τ).trans_eq (by
    change 160*(sqrt n*dist x y) = (160*sqrt n)*dist x y; ring)

def prefixBlock (u : RawInput 1) (d s : unitInterval) : Upper.Block 1 :=
  ⟨⟨d.val*s.val,mul_nonneg d.2.1 s.2.1⟩,coarseInput u d.val⟩

def prefixJoint {n : ℕ} (P : Ensemble n 1) (u : RawInput 1) (s : unitInterval)
    (p : JointCube P × unitInterval) : JointCube P :=
  fun i => Upper.advance (P.unit i) (prefixBlock u p.2 s) (p.1 i)

theorem prefixJoint_lipschitz {n : ℕ} (P : Ensemble n 1) (u : RawInput 1) (s : unitInterval) :
    LipschitzWith ⟨341*exp 340,by positivity⟩ (prefixJoint P u s) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).mpr
  intro i
  have e := dilated_stability (P.unit i) u (x.1 i) (y.1 i) x.2.2 y.2.2 s.2
  apply e.trans
  have hx : dist (x.1 i).val (y.1 i).val ≤ dist x y := (dist_le_pi_dist x.1 y.1 i).trans (show dist x.1 y.1 ≤ dist x y by rw [Prod.dist_eq]; exact le_max_left _ _)
  have hd : |x.2.val-y.2.val| ≤ dist x y := by change dist x.2 y.2 ≤ dist x y; rw [Prod.dist_eq]; exact le_max_right _ _
  change (dist (x.1 i).val (y.1 i).val + 340*|x.2.val-y.2.val|)*exp 340 ≤ (341*exp 340)*dist x y
  nlinarith only [mul_le_mul_of_nonneg_right hx (exp_pos 340).le,mul_le_mul_of_nonneg_right hd (exp_pos 340).le]

/-- A fixed finite history label may vary with lookup arguments. Its reached
physical endpoint is the quantity that must be locally Lipschitz. -/
def RegularHistory {n : ℕ} {X : Type*} [PseudoMetricSpace X] (P : Ensemble n 1) (c : X → History 1) : Prop :=
  LocallyLipschitz (fun v => jointReached P (c v))

theorem RegularHistory.test_regular {n : ℕ} {X : Type*} [PseudoMetricSpace X] {P : Ensemble n 1}
    {c : X → History 1} (hc : RegularHistory P c) (τ : Observation 1) :
    LocallyLipschitz (fun v => test P τ (c v)) := by
  simpa only [Function.comp_def,jointTest_reached] using (jointTest_lipschitz P τ).locallyLipschitz.comp hc

theorem RegularHistory.append_prefix {n : ℕ} {X : Type*} [PseudoMetricSpace X] {P : Ensemble n 1}
    {c : X → History 1} (hc : RegularHistory P c) (u : RawInput 1) {d : X → unitInterval}
    (hd : LocallyLipschitz d) (s : unitInterval) :
    RegularHistory P (fun v => appendBlock (c v) (prefixBlock u (d v) s)) := by
  have e v : jointReached P (appendBlock (c v) (prefixBlock u (d v) s)) = prefixJoint P u s (jointReached P (c v),d v) :=
    funext (jointReached_append P (c v) (prefixBlock u (d v) s))
  unfold RegularHistory
  simp only [e]
  exact (prefixJoint_lipschitz P u s).locallyLipschitz.comp (hc.prodMk hd)

theorem fixedJoint_lipschitz {n : ℕ} (P : Ensemble n 1) (b : Upper.Block 1) :
    LipschitzWith ⟨sqrt n, sqrt_nonneg _⟩ (fun x : JointCube P => fun i => Upper.advance (P.unit i) b (x i)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (dist_pi_le_iff (mul_nonneg (sqrt_nonneg _) dist_nonneg)).mpr
  intro i
  apply (Upper.sup_le_euclidean ..).trans ((Upper.advance_contracts ..).trans _)
  apply (mul_le_of_le_one_left (sqrt_nonneg _) (exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr b.duration.coe_nonneg) (by norm_num)))).trans
  apply Upper.coord_to_euclidean dist_nonneg
  intro j
  exact (dist_le_pi_dist (x i).val (y i).val j).trans (dist_le_pi_dist x y i)

theorem RegularHistory.append_fixed {n : ℕ} {X : Type*} [PseudoMetricSpace X] {P : Ensemble n 1}
    {c : X → History 1} (hc : RegularHistory P c) (b : Upper.Block 1) :
    RegularHistory P (fun v => appendBlock (c v) b) := by
  have e v : jointReached P (appendBlock (c v) b) = fun i => Upper.advance (P.unit i) b (jointReached P (c v) i) :=
    funext (jointReached_append P (c v) b)
  unfold RegularHistory
  simp only [e]
  exact (fixedJoint_lipschitz P b).locallyLipschitz.comp hc

theorem RegularHistory.weights {n : ℕ} {X : Type*} [PseudoMetricSpace X] {P : Ensemble n 1} {δ : ℝ}
    {T : ℝ≥0} {a b : Past 1 T} (lib : ChordLibrary P δ a b) {c : X → History 1} (hc : RegularHistory P c) :
    LocallyLipschitz (fun v => lib.exactWeights (c v)) :=
  lib.regular.comp (locallyLipschitz_fin _ (fun j => hc.test_regular (lib.query j)))

end PredictiveMemory.Cubic
