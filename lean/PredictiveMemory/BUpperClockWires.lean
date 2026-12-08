import PredictiveMemory.BUpperScheduleGrid
import PredictiveMemory.UpperBlend

/-! A bounded list of clock functions is evaluated inside the simulator
law. Recovering the list from the one running clock uses no state. -/
noncomputable section
open Set Filter Real Metric
open scoped NNReal Topology
namespace PredictiveMemory.Cubic.Schedule

structure ClockSignal where
  value : ℝ → ℝ
  regular : LocallyLipschitz value
  bounded : ∃ C : ℝ, ∀ t,|value t| ≤ C

namespace ClockSignal

def add (f g : ClockSignal) : ClockSignal where
  value t := f.value t+g.value t
  regular := f.regular.add g.regular
  bounded := by
    obtain ⟨A,h⟩ := f.bounded; obtain ⟨B,k⟩ := g.bounded
    exact ⟨A+B,fun t => (abs_add_le ..).trans (add_le_add (h t) (k t))⟩

def mulConst (f : ClockSignal) (k : ℝ) : ClockSignal where
  value t := k*f.value t
  regular := (show ContDiff ℝ 1 (fun x : ℝ => k*x) by fun_prop).locallyLipschitz.comp f.regular
  bounded := by
    obtain ⟨A,h⟩ := f.bounded
    refine ⟨|k| * A,fun t => ?_⟩
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h t) (abs_nonneg _)

private def normalizer (f : ClockSignal) := |f.bounded.choose|+1
private theorem positive (f : ClockSignal) : 0 < normalizer f := by unfold normalizer; positivity

variable {ι : Type} [Fintype ι]

def phase (f : ι → ClockSignal) (t : ℝ) : Control (Fintype.card ι) :=
  ⟨fun j => let i := (Fintype.equivFin ι).symm j; (f i).value t/normalizer (f i),by
    intro j
    let i := (Fintype.equivFin ι).symm j
    rw [abs_div,abs_of_pos (positive (f i)),div_le_one (positive (f i))]
    exact ((f i).bounded.choose_spec t).trans ((le_abs_self _).trans (by dsimp [normalizer]; linarith))⟩

theorem phase_regular (f : ι → ClockSignal) : LocallyLipschitz (phase f) := by
  have h := locallyLipschitz_fin (fun t => (phase f t).val) fun j => by
    let i := (Fintype.equivFin ι).symm j
    exact (show ContDiff ℝ 1 (fun x : ℝ => x/normalizer (f i)) by fun_prop).locallyLipschitz.comp (f i).regular
  exact h

def read (f : ι → ClockSignal) (i : ι) (z : Control (Fintype.card ι)) :=
  z.val (Fintype.equivFin ι i)*normalizer (f i)

theorem read_regular (f : ι → ClockSignal) (i : ι) : LocallyLipschitz (read f i) :=
  (show ContDiff ℝ 1 (fun x : ℝ => x*normalizer (f i)) by fun_prop).locallyLipschitz.comp
    ((LipschitzWith.eval (α:=fun _ : Fin (Fintype.card ι) => ℝ) (Fintype.equivFin ι i)).restrict _).locallyLipschitz

theorem read_time (f : ι → ClockSignal) (i : ι) (t : ℝ) : read f i (phase f t)=(f i).value t := by
  simp only [read,phase,Equiv.symm_apply_apply]
  exact div_mul_cancel₀ _ (positive _).ne'

end ClockSignal

/-- A finite array of local Lipschitz functions with different metric
codomains (for instance a time fraction paired with several register rows). -/
theorem regular_array {X : Type*} [PseudoEMetricSpace X] {ι : Type*} [Fintype ι]
    {Y : ι → Type*} [∀ i,PseudoMetricSpace (Y i)] (f : X → (i : ι) → Y i)
    (h : ∀ i, LocallyLipschitz (fun x => f x i)) : LocallyLipschitz f := by
  classical
  intro x
  choose K S hS hK using fun i => h i x
  refine ⟨Finset.univ.sup K,⋂ i,S i,iInter_mem.mpr hS,?_⟩
  intro y hy z hz
  exact edist_pi_le_iff.mpr fun i => (hK i (mem_iInter.mp hy i) (mem_iInter.mp hz i)).trans
    (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ i))) bot_le)

theorem blend_signal {H : ℝ} (hh : 0 < H) (b : Fin 3 → ClockSignal)
    (actual : ∀ j t, (b j).value t=Upper.rawBlend H j (max 0 t)) :
    ∃ f : Fin 3 → ClockSignal, (∀ j t,(f j).value t=(b j).value t/(∑ k,(b k).value t)) ∧
      (∀ j t,0 ≤ (f j).value t) ∧ (∀ t,∑ j,(f j).value t=1) := by
  let m := fun t => ∑ j,(b j).value t
  have mpos (t) : 0 < m t := by simpa only [m,actual] using Upper.blend_mass hh (max 0 t)
  have reg : LocallyLipschitz m := by
    simp only [m,Fin.sum_univ_three]; exact ((b 0).regular.add (b 1).regular).add (b 2).regular
  have inv : LocallyLipschitz (fun t => (m t)⁻¹) := by
    intro x
    obtain ⟨k,t,ht,hk⟩ := reg x
    obtain ⟨C,s,hs,hC⟩ := (contDiffAt_inv ℝ (n:=1) (mpos x).ne').exists_lipschitzOnWith
    refine ⟨C*k,t ∩ m ⁻¹' s,inter_mem ht (reg.continuous.continuousAt hs),?_⟩
    exact hC.comp (hk.mono inter_subset_left) ((mapsTo_preimage m s).mono_left inter_subset_right)
  have nn (j t) : 0 ≤ (b j).value t := by rw [actual]; exact Upper.rawBlend_nonneg .. 
  let f := fun j => ClockSignal.mk (fun t => (b j).value t/m t)
    (by simpa only [div_eq_mul_inv] using (show ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1*p.2) by fun_prop).locallyLipschitz.comp ((b j).regular.prodMk inv))
    (by refine ⟨1,fun t => ?_⟩; rw [abs_of_nonneg (div_nonneg (nn j t) (mpos t).le),div_le_one (mpos t)]
        exact Finset.single_le_sum (fun i _ => nn i t) (Finset.mem_univ j))
  refine ⟨f,fun _ _ => rfl,fun j t => div_nonneg (nn j t) (mpos t).le,?_⟩
  intro t; change (∑ i,(b i).value t/m t)=1
  rw [←Finset.sum_div]; exact div_self (mpos t).ne'

end PredictiveMemory.Cubic.Schedule
