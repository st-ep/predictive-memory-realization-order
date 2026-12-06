import PredictiveMemory.Model
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp

/-! Running one real register for every physical coordinate. This theorem
uses ambient locally Lipschitz laws; the bilinear laws have this regularity
on their full real domain. -/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology NNReal

namespace PredictiveMemory

theorem locallyLipschitz_fin {α : Type*} [PseudoEMetricSpace α]
    {n : ℕ} (f : α → State n) (h : ∀ j, LocallyLipschitz (fun x => f x j)) :
    LocallyLipschitz f := by
  classical
  intro x
  choose K S hS hK using fun j => h j x
  refine ⟨Finset.univ.sup K, ⋂ j, S j, iInter_mem.mpr hS, ?_⟩
  intro a ha b hb
  apply edist_pi_le_iff.mpr
  intro j
  exact (hK j (mem_iInter.mp ha j) (mem_iInter.mp hb j)).trans
    (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ j))) bot_le)

/-- View the contiguous block belonging to unit i in a flattened population. -/
def stateBlock {N n : ℕ} (i : Fin N) (z : State (N*n)) : State n :=
  fun j => z (finProdFinEquiv (i,j))

theorem block_lipschitz {N n : ℕ} (i : Fin N) :
    LipschitzWith 1 (stateBlock (n := n) i) := by
  apply LipschitzWith.of_edist_le
  intro x y
  exact edist_pi_le_iff.mpr fun j => edist_le_pi_edist x y (finProdFinEquiv (i,j))

/-- An admissible extension of the laws off the cube allows the actual
population trajectories to serve as a zero-error predictor. -/
theorem exact_online_of_extension {n m : ℕ} (P : Ensemble n m)
    (field : Fin P.population → State n → Control m → State n)
    (read : Fin P.population → State n → ℝ)
    (hF : ∀ i, LocallyLipschitz fun p : State n × Control m => field i p.1 p.2)
    (hG : ∀ i, Continuous (read i))
    (field_eq : ∀ i x, x ∈ cube n → ∀ u, field i x u = (P.unit i).field x u)
    (read_eq : ∀ i x, x ∈ cube n → read i x = (P.unit i).readout x) :
    OnlineFeasible P 0 (P.population*n) := by
  let idx : Fin (P.population*n) → Fin P.population × Fin n := finProdFinEquiv.symm
  let F (z : State (P.population*n)) (u : Control m) (k : Fin (P.population*n)) :=
    field (idx k).1 (stateBlock (idx k).1 z) u (idx k).2
  let G (z : State (P.population*n)) := ∑ i, P.weight i * read i (stateBlock i z)
  let X (u : Input m) (t : ℝ) (k : Fin (P.population*n)) :=
    (P.unit (idx k).1).trajectory 0 (zero_mem_cube n) u t (idx k).2
  have block (u : Input m) (t : ℝ) (i : Fin P.population) :
      stateBlock i (X u t) = (P.unit i).trajectory 0 (zero_mem_cube n) u t := by
    ext j
    simp only [stateBlock, X, idx, Equiv.symm_apply_apply]
  have hreg : LocallyLipschitz fun p : State (P.population*n) × Control m => F p.1 p.2 := by
    apply locallyLipschitz_fin
    intro k
    let i := (idx k).1
    let j := (idx k).2
    exact (LipschitzWith.eval (α := fun _ : Fin n => ℝ) j).locallyLipschitz.comp
      ((hF i).comp (((block_lipschitz i).comp LipschitzWith.prod_fst).locallyLipschitz.prodMk
        LipschitzWith.prod_snd.locallyLipschitz))
  have hcont : Continuous G := continuous_finset_sum _ fun i _ =>
    continuous_const.mul ((hG i).comp (block_lipschitz i).continuous)
  have hini (u : Input m) : X u 0 = 0 := by ext k; simp [X, NormalizedUnit.initial]
  have hsol (u : Input m) : Solves F u (X u) := by
    intro T t ht
    let unitForcing (i : Fin P.population) (s : ℝ) :=
      (P.unit i).toUnitLaw.field ((P.unit i).trajectory 0 (zero_mem_cube n) u s) ((inputRep u).val s)
    have hi (i : Fin P.population) : IntegrableOn (unitForcing i) (Icc 0 t) :=
      ((P.unit i).solves _ _ u T t ht).1
    have heq (s : ℝ) (hs : 0 ≤ s) (k : Fin (P.population*n)) :
        F (X u s) ((inputRep u).val s) k = unitForcing (idx k).1 s (idx k).2 := by
      let U := P.unit (idx k).1
      have hmem := U.invariant u (U.trajectory 0 (zero_mem_cube n) u) ⟨s,hs⟩
        (by rw [U.initial]; exact zero_mem_cube n) (U.solves _ _ _ _)
      simpa only [F,block,unitForcing] using congrFun (field_eq (idx k).1 _ hmem ((inputRep u).val s)) (idx k).2
    have hae (k : Fin (P.population*n)) :
        (fun s => F (X u s) ((inputRep u).val s) k) =ᵐ[volume.restrict (Icc 0 t)]
          (fun s => unitForcing (idx k).1 s (idx k).2) := by
      filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Icc (a:=(0:ℝ)) (b:=t))] with s hs
      exact heq s hs.1 k
    have hflat (k : Fin (P.population*n)) :
        IntegrableOn (fun s => F (X u s) ((inputRep u).val s) k) (Icc 0 t) :=
      (integrable_congr (hae k)).mpr ((hi _).eval _)
    refine ⟨Integrable.of_eval hflat, ?_⟩
    ext k
    have hu := congrFun (((P.unit (idx k).1).solves 0 (zero_mem_cube n) u T t ht).2) (idx k).2
    rw [Pi.add_apply, eval_integral hflat, integral_congr_ae (hae k)]
    rw [Pi.add_apply, eval_integral (fun j => (hi (idx k).1).eval j)] at hu
    exact hu
  let Z : Predictor (P.population*n) m := ⟨F, hreg, 0, G, hcont, X, hini, hsol⟩
  refine ⟨Z, fun u t => ?_⟩
  change |G (X u t) - output P u t| ≤ 0
  have hmem (i : Fin P.population) :=
    (P.unit i).invariant u ((P.unit i).trajectory 0 (zero_mem_cube n) u) t
      (by rw [NormalizedUnit.initial]; exact zero_mem_cube n) ((P.unit i).solves _ _ _ _)
  simp only [G,block,fun i => read_eq i _ (hmem i),output,sub_self,abs_zero,le_refl]

/-- For ambient locally Lipschitz unit laws the identity is already a
suitable extension. -/
theorem exact_online_of_regular {n m : ℕ} (P : Ensemble n m)
    (hF : ∀ i, LocallyLipschitz fun p : State n × Control m => (P.unit i).toUnitLaw.field p.1 p.2)
    (hG : ∀ i, Continuous (P.unit i).readout) : OnlineFeasible P 0 (P.population*n) :=
  exact_online_of_extension P _ _ hF hG (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)

/-- In particular, the printed two-state polynomial laws give an exact
predictor, with two registers per unit, for their scalar readout. -/
theorem exact_online_bilinear (P : Ensemble 2 1) (rate coupling : Fin P.population → ℝ)
    (first : ∀ i x u, (P.unit i).toUnitLaw.field x u 0 = -rate i * x 0 + u.val 0)
    (second : ∀ i x u, (P.unit i).toUnitLaw.field x u 1 = -x 1 + coupling i * u.val 0 * x 0)
    (read : ∀ i x, (P.unit i).readout x = x 1) : OnlineFeasible P 0 (P.population*2) := by
  apply exact_online_of_regular
  · intro i
    let B (p : State 2 × State 1) : State 2 :=
      ![-rate i * p.1 0 + p.2 0, -p.1 1 + coupling i * p.2 0 * p.1 0]
    have hs : ContDiff ℝ 1 B := by
      apply contDiff_pi.mpr
      intro j
      fin_cases j <;> simp [B] <;> fun_prop
    have he : (fun p : State 2 × Control 1 => (P.unit i).toUnitLaw.field p.1 p.2) =
        B ∘ (fun p : State 2 × Control 1 => (p.1, p.2.val)) := by
      ext p j
      fin_cases j <;> simp [B, first, second]
    rw [he]
    exact hs.locallyLipschitz.comp (LipschitzWith.prod_fst.prodMk
      ((LipschitzWith.subtype_val (cube 1)).comp LipschitzWith.prod_snd)).locallyLipschitz
  · intro i
    simpa only [show (P.unit i).readout = fun x : State 2 => x 1 from funext (read i)] using
      (continuous_apply (1 : Fin 2) : Continuous fun x : State 2 => x 1)

end PredictiveMemory
