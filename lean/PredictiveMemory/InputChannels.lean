import PredictiveMemory.ObservableSphere
import PredictiveMemory.InputMetric

/-! Extra input channels have zero fields. The prescribed scalar pasts and
futures embed into the larger cube with the same observation at the same cut. -/
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology
namespace PredictiveMemory
namespace Channels

structure Map (a b : ℕ) where
  val : Control a → Control b
  measurable : Measurable val

def Map.raw {a b : ℕ} (f : Map a b) (u : RawInput a) : RawInput b :=
  ⟨f.val ∘ u.val, f.measurable.comp u.property⟩

def Map.classes {a b : ℕ} (f : Map a b) {μ : Measure ℝ} :
    Quotient (inputSetoid a μ) → Quotient (inputSetoid b μ) :=
  Quotient.map f.raw (fun _ _ (h : _ =ᵐ[μ] _) => h.mono (fun _ he => congrArg f.val he))

theorem Map.rep {a b : ℕ} (f : Map a b) {μ : Measure ℝ}
    (u : Quotient (inputSetoid a μ)) :
    (f.classes u).out.val =ᵐ[μ] (f.raw u.out).val := by
  exact @Quotient.exact _ (inputSetoid b μ) (f.classes u).out (f.raw u.out)
    ((Quotient.out_eq (f.classes u)).trans (congrArg f.classes (Quotient.out_eq u).symm))

theorem Map.concat_eq {a b : ℕ} (f : Map a b) (T : ℝ≥0) (a₀ : Past a T) (v : Input a) :
    f.classes (concat T a₀ v) = concat T (f.classes a₀) (f.classes v) := by
  apply Quotient.sound
  change (f.raw (concatRaw T a₀ v)).val =ᵐ[volume.restrict (Ici 0)]
    (concatRaw T (f.classes a₀) (f.classes v)).val
  have hp := f.rep a₀
  have hv := f.rep v
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hp
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ici] at hv
  have hh := (measurePreserving_add_right (volume : Measure ℝ) (-(T:ℝ))).quasiMeasurePreserving.tendsto_ae hv
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ici]
  filter_upwards [hp, hh] with s hs ht hs0
  by_cases he : s < (T:ℝ)
  · simpa [raw,concatRaw,Set.piecewise,he,pastRep] using (hs ⟨hs0,he.le⟩).symm
  · have ht' := ht (show 0 ≤ s + -(T:ℝ) by linarith)
    simpa [raw,concatRaw,Set.piecewise,he,sub_eq_add_neg,inputRep] using ht'.symm

def first {m : ℕ} (i : Fin m) : Map m 1 where
  val x := ⟨fun _ => x.val i, fun _ => x.property i⟩
  measurable := by
    apply Measurable.subtype_mk
    apply measurable_pi_lambda
    intro _
    exact (measurable_pi_apply i).comp measurable_subtype_coe

def copy (m : ℕ) : Map 1 m where
  val x := ⟨fun _ => x.val 0, fun _ => x.property 0⟩
  measurable := by
    apply Measurable.subtype_mk
    apply measurable_pi_lambda
    intro _
    exact (measurable_pi_apply (0:Fin 1)).comp measurable_subtype_coe

theorem first_copy {m : ℕ} (i : Fin m) {μ : Measure ℝ} (u : Quotient (inputSetoid 1 μ)) :
    (first i).classes ((copy m).classes u) = u := by
  induction u using Quotient.inductionOn with
  | _ u =>
    apply Quotient.sound
    change ((first i).raw ((copy m).raw u)).val =ᵐ[μ] u.val
    exact Eventually.of_forall fun s => Subtype.ext (funext fun j : Fin 1 => by
      have hj : j = 0 := Subsingleton.elim _ _
      subst j; rfl)

theorem copy_dist {m : ℕ} {T : ℝ≥0} (a b : Past 1 T) :
    pastDist ((copy m).classes a) ((copy m).classes b) ≤ pastDist a b := by
  apply integral_mono_ae (pastDist_integrable ..) (pastDist_integrable ..)
  filter_upwards [(copy m).rep a,(copy m).rep b] with s ha hb
  change ‖(((copy m).classes a).out.val s).val - (((copy m).classes b).out.val s).val‖ ≤ _
  rw [ha,hb]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  exact fun _ => norm_le_pi_norm (((pastRep a).val s).val - ((pastRep b).val s).val) 0

def law {n m : ℕ} (i : Fin m) (U : UnitLaw n 1) : UnitLaw n m where
  drift := U.drift
  actuator j := if j = i then U.actuator 0 else fun _ => 0
  readout := U.readout

theorem field_eq {n m : ℕ} (i : Fin m) (U : UnitLaw n 1) (x : State n) (u : Control m) :
    (law i U).field x u = U.field x ((first i).val u) := by
  funext j
  simp [law,UnitLaw.field,first,ite_apply, mul_ite]

private theorem solves_iff {n m : ℕ} (i : Fin m) (U : UnitLaw n 1)
    (u : Input m) (x : ℝ → State n) (T : ℝ≥0) :
    SolvesThrough (law i U).field u x T ↔ SolvesThrough U.field ((first i).classes u) x T := by
  have h := (first i).rep u
  have he (t : ℝ) :
      (fun s => (law i U).field (x s) ((inputRep u).val s)) =ᵐ[volume.restrict (Icc 0 t)]
      (fun s => U.field (x s) ((inputRep ((first i).classes u)).val s)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self h] with s hs
    rw [field_eq]
    exact congrArg _ hs.symm
  constructor <;> intro hsol t ht
  · exact ⟨(integrable_congr (he t)).mp (hsol t ht).1,
      (hsol t ht).2.trans (congrArg _ (integral_congr_ae (he t)))⟩
  · exact ⟨(integrable_congr (he t)).mpr (hsol t ht).1,
      (hsol t ht).2.trans (congrArg _ (integral_congr_ae (he t).symm))⟩

def unit {n m : ℕ} (i : Fin m) (U : NormalizedUnit n 1) : NormalizedUnit n m where
  toUnitLaw := law i U.toUnitLaw
  drift_holo := U.drift_holo
  readout_holo := U.readout_holo
  actuator_holo j b := by
    by_cases h : j = i
    · simpa [law,h] using U.actuator_holo 0 b
    · simp [law,h]
      exact ⟨fun _ => 0, differentiableOn_const _, by simp, by simp⟩
  drift_rest := U.drift_rest
  readout_rest := U.readout_rest
  trajectory x hx u := U.trajectory x hx ((first i).classes u)
  initial x hx u := U.initial x hx _
  solves x hx u T := (solves_iff ..).mpr (U.solves x hx ((first i).classes u) T)
  invariant u x T hx hs := U.invariant _ x T hx ((solves_iff ..).mp hs)
  contracts u x y s t h hx hy hs ht := U.contracts _ x y s t h hx hy
    ((solves_iff ..).mp hs) ((solves_iff ..).mp ht)

def plant {n m : ℕ} (i : Fin m) (P : Ensemble n 1) : Ensemble n m where
  population := P.population
  unit j := unit i (P.unit j)
  weight := P.weight
  weight_pos := P.weight_pos
  weight_sum := P.weight_sum

theorem cut_eq {n m : ℕ} (i : Fin m) (P : Ensemble n 1) (T : ℝ≥0) (a : Past 1 T)
    (v : Input 1) (t : ℝ≥0) :
    cutOutput (plant i P) T ((copy m).classes a) ((copy m).classes v) t = cutOutput P T a v t := by
  change output P ((first i).classes (concat T _ _)) (T+t) = _
  rw [← (copy m).concat_eq,first_copy]
  rfl

def extendSphere {n m N : ℕ} {P : Ensemble n 1} {gain : ℝ} (i : Fin m)
    (S : ObservableSphere P N gain) : ObservableSphere (plant i P) N gain where
  cut := S.cut
  past p := (copy m).classes (S.past p)
  continuous_past p η hη := by
    obtain ⟨δ,hδ,h⟩ := S.continuous_past p η hη
    exact ⟨δ,hδ,fun q hq => (copy_dist ..).trans_lt (h q hq)⟩
  read_pair p := by
    obtain ⟨v,t,h⟩ := S.read_pair p
    exact ⟨(copy m).classes v,t,by simpa only [cut_eq] using h⟩

end Channels
end PredictiveMemory
