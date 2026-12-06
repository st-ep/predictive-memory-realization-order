import PredictiveMemory.LowerFamilyPopulation
import PredictiveMemory.LowerFamilyCharacters
import PredictiveMemory.LowerPulseFlow

/-! A joint state has one first coordinate per sign type and exactly one copy of
each transverse coordinate. All units see the same physical scalar input. -/
noncomputable section
open scoped BigOperators NNReal
open Finset Set MeasureTheory
namespace PredictiveMemory.LowerFamily

abbrev N (n k : ℕ) := Fintype.card (Units n k)
abbrev Joint (n k : ℕ) := State (N n k+n)

def firstIndex {n k : ℕ} (ξ : Units n k) : Fin (N n k+n) := ((Fintype.equivFin _) ξ).castAdd n

def transverseIndex (n k : ℕ) (j : Fin n) : Fin (N n k+n) := j.natAdd (N n k)

def jointLocal {n k : ℕ} (x : Joint n k) (ξ : Units n k) : State (n+1) :=
  Fin.cases (x (firstIndex ξ)) (fun j => x (transverseIndex n k j))

@[simp] theorem jointLocal_zero {n k : ℕ} (ξ : Units n k) : jointLocal 0 ξ = 0 := by
  funext j; exact Fin.cases rfl (fun _ => rfl) j

def pack {n k : ℕ} (first : Units n k → ℝ) (transverse : Fin n → ℝ) : Joint n k :=
  Fin.addCases (fun i => first ((Fintype.equivFin _).symm i)) transverse

@[simp] theorem pack_first {n k : ℕ} (f : Units n k → ℝ) (g : Fin n → ℝ) (ξ : Units n k) :
    pack f g (firstIndex ξ) = f ξ := by simp [pack,firstIndex]

@[simp] theorem pack_transverse {n k : ℕ} (f : Units n k → ℝ) (g : Fin n → ℝ) (j : Fin n) :
    pack f g (transverseIndex n k j) = g j := by simp [pack,transverseIndex]

theorem local_mem {n k : ℕ} {x : Joint n k} (hx : x ∈ cube _) (ξ : Units n k) : jointLocal x ξ ∈ cube _ := by
  intro j; refine Fin.cases (hx (firstIndex ξ)) (fun i => hx (transverseIndex n k i)) j

def jointField {n k : ℕ} (x : Joint n k) (u : Control 1) : Joint n k :=
  pack (fun ξ => (law ξ).field (jointLocal x ξ) u 0)
    (fun j => -rate j.succ * x (transverseIndex n k j) + u.val 0 * (1/8))

theorem jointField_local {n k : ℕ} (x : Joint n k) (u : Control 1) (ξ : Units n k) :
    jointLocal (jointField x u) ξ = (law ξ).field (jointLocal x ξ) u := by
  funext j; refine Fin.cases (by simp [jointField,jointLocal]) (fun i => ?_) j
  simp [jointField,jointLocal,law_field]

private theorem transverse_path {n k : ℕ} (ξ : Units n k) {x : ℝ → State (n+1)} {u : Input 1} {T : ℝ≥0}
    (hx : SolvesThrough (law ξ).field u x T) (j : Fin n) :
    x T j.succ = Bilinear.response (rate j.succ) (x 0 j.succ) (fun s => ((inputRep u).val s).val 0 * (1/8)) T := by
  obtain ⟨_,he⟩ := response_of_solves hx j.succ (rate j.succ)
  have h := he T ⟨T.2,le_rfl⟩; simpa [law_field] using h

def jointPath {n k : ℕ} (hk : 0<k) (z : Joint n k) (hz : z ∈ cube _) (u : Input 1) (t : ℝ) : Joint n k :=
  pack (fun ξ => (unit hk ξ).trajectory (jointLocal z ξ) (local_mem hz ξ) u t 0)
    (fun j => Bilinear.response (rate j.succ) (z (transverseIndex n k j)) (fun s => ((inputRep u).val s).val 0 * (1/8)) t)

/-- The physical solution in every local unit is the projection of the same joint path. -/
theorem jointPath_local {n k : ℕ} (hk : 0<k) (z : Joint n k) (hz : z ∈ cube _) (u : Input 1) (t : ℝ≥0) (ξ : Units n k) :
    jointLocal (jointPath hk z hz u t) ξ = (unit hk ξ).trajectory (jointLocal z ξ) (local_mem hz ξ) u t := by
  funext i; refine Fin.cases (by simp [jointPath,jointLocal]) (fun j => ?_) i
  have h := transverse_path ξ ((unit hk ξ).solves (jointLocal z ξ) (local_mem hz ξ) u t) j
  rw [(unit hk ξ).initial] at h; simpa [jointPath,jointLocal] using h.symm

theorem jointPath_initial {n k : ℕ} (hk : 0<k) (z : Joint n k) (hz : z ∈ cube _) (u : Input 1) :
    jointPath hk z hz u 0 = z := by
  funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [jointPath,pack,NormalizedUnit.initial,jointLocal,firstIndex]
  · simp [jointPath,pack,transverseIndex]

theorem jointPath_solves {n k : ℕ} (hk : 0<k) (z : Joint n k) (hz : z ∈ cube _) (u : Input 1) :
    Solves (@jointField n k) u (jointPath hk z hz u) := by
  let X := jointPath hk z hz u
  let V := fun t => jointField (X t) ((inputRep u).val t)
  intro T t ht
  have hi (ξ : Units n k) := (unit hk ξ).solves (jointLocal z ξ) (local_mem hz ξ) u T t ht
  have hproj (ξ : Units n k) (s : ℝ) (hs : 0≤s) : jointLocal (X s) ξ = (unit hk ξ).trajectory (jointLocal z ξ) (local_mem hz ξ) u s :=
    jointPath_local hk z hz u ⟨s,hs⟩ ξ
  have hloc (ξ : Units n k) (i : Fin (n+1)) :
      IntegrableOn (fun s => jointLocal (V s) ξ i) (Icc 0 t) ∧
      jointLocal (X t) ξ i = jointLocal (X 0) ξ i + ∫ s in Icc 0 t, jointLocal (V s) ξ i := by
    let Y := (unit hk ξ).trajectory (jointLocal z ξ) (local_mem hz ξ) u
    have he : (fun s => jointLocal (V s) ξ i) =ᵐ[volume.restrict (Icc 0 t)]
        fun s => (law ξ).field (Y s) ((inputRep u).val s) i := by
      filter_upwards [ae_restrict_mem (μ:= (volume : Measure ℝ)) (measurableSet_Icc (a:=(0:ℝ)) (b:=t))] with s hs
      dsimp [V]; rw [jointField_local,hproj ξ s hs.1]
    refine ⟨(integrable_congr he).mpr ((hi ξ).1.eval i),?_⟩
    rw [integral_congr_ae he,hproj ξ t ht.1,hproj ξ 0 le_rfl]
    have hh := congrFun (hi ξ).2 i
    rwa [Pi.add_apply,eval_integral (fun j => (hi ξ).1.eval j)] at hh
  have hh (j : Fin (N n k+n)) : IntegrableOn (fun s => V s j) (Icc 0 t) ∧ X t j = X 0 j + ∫ s in Icc 0 t, V s j := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [jointLocal,firstIndex] using hloc ((Fintype.equivFin _).symm i) 0
    · exact hloc (fun _ => true) i.succ
  refine ⟨Integrable.of_eval (fun i => (hh i).1),?_⟩; ext1 i
  rw [Pi.add_apply,eval_integral (fun i => (hh i).1)]; exact (hh i).2

theorem population_output {n k : ℕ} (hk : 0<k) (u : Input 1) (t : ℝ≥0) :
    output (population n k hk) u t = (N n k : ℝ)⁻¹ * ∑ ξ : Units n k, jointPath hk 0 (zero_mem_cube _) u t (firstIndex ξ) := by
  simp only [output,population,jointPath,pack_first,jointLocal_zero,unit,law,Finset.mul_sum]
  apply Fintype.sum_equiv (Fintype.equivFin _).symm; intro a
  rfl

end PredictiveMemory.LowerFamily
