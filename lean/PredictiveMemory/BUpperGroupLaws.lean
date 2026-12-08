import PredictiveMemory.BUpperRegularRows

/-! The group and bank laws are finite combinations of earlier word samples,
coarse programs, and genuine projected histories. They can be evaluated
directly at clock-derived durations and the existing finite register vector. -/
noncomputable section
open Set Metric Finset
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

def durationNN (d : unitInterval) : ℝ≥0 := ⟨d.val,d.2.1⟩

theorem prefixBlock_as_cell (u : RawInput 1) (d s : unitInterval) : prefixBlock u d s =
    cellPrefix (coarseInput u d.val) (durationNN d) (d.val*s.val) := by
  have hs : d.val*s.val ∈ Icc (0:ℝ) d.val := ⟨mul_nonneg d.2.1 s.2.1,mul_le_of_le_one_right d.2.1 s.2.2⟩
  have e := congrArg Subtype.val (projIcc_of_mem d.2.1 hs)
  unfold prefixBlock cellPrefix durationNN
  congr 2
  exact e.symm

variable {n : ℕ} {P : Ensemble n 1} {X : Type*} [PseudoMetricSpace X]

structure ProgramLaw (X : Type*) [PseudoMetricSpace X] where
  N : ℕ
  program : Fin N → RawInput 1
  weight : Fin N → X → ℝ
  regular : ∀ i, LocallyLipschitz (weight i)
  nonneg : ∀ i θ, 0 ≤ weight i θ
  probability : ∀ θ, ∑ i, weight i θ = 1
  duration : X → unitInterval
  duration_regular : LocallyLipschitz duration

def ProgramLaw.eval (m : ProgramLaw X) (θ : X) : CoarseMixture :=
  ⟨m.N,fun i => prefixBlock (m.program i) (m.duration θ) 1,fun i => m.weight i θ,fun i => m.nonneg i θ,m.probability θ⟩

namespace LawRow

def transport (m : ProgramLaw X) (r : LawRow P X) : LawRow P X :=
  combine m.weight m.regular (fun i => appendPrefix r (m.program i) m.duration m.duration_regular 1)

theorem eval_transport (m : ProgramLaw X) (r : LawRow P X) (θ : X) :
    eval (transport m r) θ = HistoryRow.push (m.eval θ) (eval r θ) := by
  simp only [transport,HistoryRow.push,eval_combine,eval_appendPrefix,ProgramLaw.eval]

def branches (r : List (Fin 3) → LawRow P X) : ℕ → List (Fin 3) → LawRow P X
  | 0,p => r p
  | k+1,p => combine (fun _ : Fin 3 => fun _ => 1) (fun _ => LocallyLipschitz.const _) (fun j => branches r k (p++[j]))

theorem eval_branches (r : List (Fin 3) → LawRow P X) (k : ℕ) (p : List (Fin 3)) (x : X) :
    eval (branches r k p) x = HistoryRow.branches (fun w => eval (r w) x) k p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => simp only [branches,HistoryRow.branches,eval_combine,ih]

def detailed {N : ℕ} (A : PulseBank) (node : Fin N → History 1) (p : X → State N) (hp : LocallyLipschitz p)
    (w : List (Fin 3)) : LawRow P X :=
  scale (fun _ => wordSign w) (LocallyLipschitz.const _) (combine (fun i θ => p θ i)
    (fun i => (LipschitzWith.eval i).locallyLipschitz.comp hp)
    (fun i => pulse A (physicalWord w) (fun _ => node i) (LocallyLipschitz.const _)))

theorem eval_detailed {N : ℕ} (A : PulseBank) (node : Fin N → History 1) (p : X → State N) (hp : LocallyLipschitz p)
    (w : List (Fin 3)) (x : X) : eval (detailed (P:=P) A node p hp w) x = HistoryRow.detailedRow A node (p x) w := by
  simp only [detailed,HistoryRow.detailedRow,eval_scale,eval_combine,eval_pulse]

def gridCoarse {N K : ℕ} (A : PulseBank) (node : Fin N → History 1) (p : X → State N) (hp : LocallyLipschitz p)
    (u : RawInput 1) (d : X → unitInterval) (hd : LocallyLipschitz d) (tick : Fin K → unitInterval)
    (b : State K) (w : List (Fin 3)) : LawRow P X :=
  let dur := fun x => (d x).val
  have heval : LipschitzWith 1 (fun y : unitInterval => y.val) := LipschitzWith.of_dist_le_mul (fun _ _ => by simp [Subtype.dist_eq])
  have hpow : LocallyLipschitz (fun x => wordSign w*(dur x)^w.length) :=
    (show ContDiff ℝ 1 (fun r : ℝ => wordSign w*r^w.length) by fun_prop).locallyLipschitz.comp
      (heval.locallyLipschitz.comp hd)
  scale _ hpow (combine (fun i θ => p θ i) (fun i => (LipschitzWith.eval i).locallyLipschitz.comp hp)
    (fun i => combine (fun k _ => b k) (fun _ => LocallyLipschitz.const _) (fun k =>
      pulse A (physicalWord w) (fun x => appendBlock (node i) (prefixBlock u (d x) (tick k)))
        (RegularHistory.append_prefix (c:=fun _ => node i) (LocallyLipschitz.const _) u hd (tick k)))))

theorem eval_gridCoarse {N K : ℕ} (A : PulseBank) (node : Fin N → History 1) (p : X → State N) (hp : LocallyLipschitz p)
    (u : RawInput 1) (d : X → unitInterval) (hd : LocallyLipschitz d) (tick : Fin K → unitInterval)
    (b : State K) (w : List (Fin 3)) (x : X) :
    eval (gridCoarse (P:=P) A node p hp u d hd tick b w) x = HistoryRow.coarseRow A node (p x) u (durationNN (d x)) tick b w := by
  simp only [gridCoarse,eval_scale,eval_combine,eval_pulse,prefixBlock_as_cell,HistoryRow.coarseRow,durationNN]
  rfl

/-- The first argument is an initial signed correction. Feeding additional
cells adds their finite rows after transporting everything through the new
coarse mixture; no earlier compressed group is an argument of this law. -/
def accumulate (r : LawRow P X) : List (ProgramLaw X × LawRow P X) → LawRow P X
  | [] => r
  | (m,c)::rest => accumulate (transport m r ++ c) rest

def propagate (r : LawRow P X) : List (ProgramLaw X) → LawRow P X
  | [] => r
  | m::l => propagate (transport m r) l

theorem eval_propagate (r : LawRow P X) (l : List (ProgramLaw X)) (x : X) :
    eval (propagate r l) x = HistoryRow.pushMany (eval r x) (l.map (fun m => m.eval x)) := by
  induction l generalizing r with
  | nil => rfl
  | cons m l ih => simp only [propagate,List.map_cons,HistoryRow.pushMany,ih,eval_transport]

theorem eval_accumulate (r : LawRow P X) (l : List (ProgramLaw X × LawRow P X)) (x : X) :
    eval (accumulate r l) x = l.foldl (fun s mc => HistoryRow.push (mc.1.eval x) s ++ eval mc.2 x) (eval r x) := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨m,c⟩
    rw [accumulate,ih,List.foldl_cons]
    congr 1
    change List.map _ (_++_) = _
    rw [List.map_append]
    exact congrArg (· ++ eval c x) (eval_transport m r x)

end LawRow
end PredictiveMemory.Cubic
