import PredictiveMemory.BUpperClockWires
import PredictiveMemory.BUpperScheduleRegular
import PredictiveMemory.BUpperRegisterLookups

noncomputable section
open Set Filter Real Metric
open scoped NNReal Topology
namespace PredictiveMemory.Cubic.Schedule.Grid

variable {B : ℕ} (G : Grid B)

private def normalizedBlend : Fin 3 → ClockSignal :=
  (blend_signal G.H_pos (fun j => ⟨G.blend j,G.blend_regular j,G.blend_bounded j⟩) (fun _ _ => rfl)).choose

private theorem normalizedBlend_spec :
    (∀ j t,(G.normalizedBlend j).value t=G.blend j t/(∑ k,G.blend k t)) ∧
    (∀ j t,0 ≤ (G.normalizedBlend j).value t) ∧ ∀ t,∑ j,(G.normalizedBlend j).value t=1 :=
  (blend_signal G.H_pos (fun j => ⟨G.blend j,G.blend_regular j,G.blend_bounded j⟩) (fun _ _ => rfl)).choose_spec

def gateSignal {q D : ℕ} (K : ℝ) : RegisterIndex q B D → ClockSignal
  | .inl ((j,i),_) => ⟨G.coarse j i,G.coarse_regular j i,G.coarse_bounded j i⟩
  | .inr (.inl ((j,d),_,w)) =>
    if w.val=0 then ⟨G.prestart j d,G.prestart_regular j d,G.prestart_bounded j d⟩
    else ⟨G.record j d,G.record_regular j d,G.record_bounded j d⟩
  | .inr (.inr ((j,g,_),_)) =>
    ClockSignal.mulConst ⟨G.permanent j g,G.permanent_regular j g,G.permanent_bounded j g⟩ K

def decaySignal {q D : ℕ} (K F : ℝ) : RegisterIndex q B D → ClockSignal
  | .inl ((j,_),_) => ClockSignal.mulConst ⟨G.idle j,G.idle_regular j,G.idle_bounded j⟩ F
  | .inr (.inl ((j,d),_,_)) =>
    ClockSignal.mulConst ⟨G.detailErase j d,G.detailErase_regular j d,G.detailErase_bounded j d⟩ F
  | .inr (.inr ((j,g,_),_)) =>
    (ClockSignal.mulConst ⟨G.permanent j g,G.permanent_regular j g,G.permanent_bounded j g⟩ K).add
      (ClockSignal.mulConst ⟨G.idle j,G.idle_regular j,G.idle_bounded j⟩ F)

abbrev ClockIndex (q B D : ℕ) := CoarseSlot B ⊕ (Fin 3 ⊕ (Fin (registerCount q B D) ⊕ Fin (registerCount q B D)))
abbrev Clock (q B D : ℕ) := Control (Fintype.card (ClockIndex q B D))

def signals {q D : ℕ} (K F : ℝ) : ClockIndex q B D → ClockSignal
  | .inl (j,i) => ⟨fun t => (G.duration j i t:ℝ),G.duration_regular j i,G.duration_bounded j i⟩
  | .inr (.inl j) => G.normalizedBlend j
  | .inr (.inr (.inl i)) => G.gateSignal K (registerAddress.symm i)
  | .inr (.inr (.inr i)) => G.decaySignal K F (registerAddress.symm i)

variable {q D : ℕ} (K F : ℝ)

def clockPhase : ℝ → Clock q B D := ClockSignal.phase (G.signals K F)
def clockWeight (j : Fin 3) : Clock q B D → ℝ := ClockSignal.read (G.signals K F) (.inr (.inl j))
def clockDuration (j : Fin 3) (i : Fin (2*B^2)) (z : Clock q B D) : unitInterval :=
  projIcc 0 1 zero_le_one (ClockSignal.read (G.signals K F) (.inl (j,i)) z)
def clockGate (z : Clock q B D) : State (registerCount q B D) :=
  fun i => ClockSignal.read (G.signals K F) (.inr (.inr (.inl i))) z
def clockDecay (z : Clock q B D) : State (registerCount q B D) :=
  fun i => ClockSignal.read (G.signals K F) (.inr (.inr (.inr i))) z

theorem clock_regular :
    LocallyLipschitz (G.clockPhase (q:=q) (D:=D) K F) ∧
    LocallyLipschitz (G.clockGate (q:=q) (D:=D) K F) ∧ LocallyLipschitz (G.clockDecay (q:=q) (D:=D) K F) :=
  ⟨ClockSignal.phase_regular _,locallyLipschitz_fin _ (fun _ => ClockSignal.read_regular _ _),
    locallyLipschitz_fin _ (fun _ => ClockSignal.read_regular _ _)⟩

theorem clockDuration_regular (j i) : LocallyLipschitz (G.clockDuration (q:=q) (D:=D) K F j i) :=
  (LipschitzWith.projIcc (zero_le_one : (0:ℝ) ≤ 1)).locallyLipschitz.comp (ClockSignal.read_regular _ _)

theorem clockWeight_regular (j) : LocallyLipschitz (G.clockWeight (q:=q) (D:=D) K F j) :=
  ClockSignal.read_regular _ _

theorem clockDuration_time (j i t) : G.clockDuration K F j i (G.clockPhase (q:=q) (D:=D) K F t)=G.duration j i t := by
  rw [clockDuration,clockPhase,ClockSignal.read_time]
  exact projIcc_of_mem _ (G.duration j i t).property

theorem clockGate_time (t) (i : RegisterIndex q B D) :
    G.clockGate K F (G.clockPhase K F t) (registerAddress i)=(G.gateSignal K i).value t := by
  simp only [clockGate,clockPhase,ClockSignal.read_time,signals,Equiv.symm_apply_apply]

theorem clockDecay_time (t) (i : RegisterIndex q B D) :
    G.clockDecay K F (G.clockPhase K F t) (registerAddress i)=(G.decaySignal K F i).value t := by
  simp only [clockDecay,clockPhase,ClockSignal.read_time,signals,Equiv.symm_apply_apply]

theorem clockWeight_time {t : ℝ} (ht : 0 ≤ t) (j : Fin 3) :
    G.clockWeight K F j (G.clockPhase (q:=q) (D:=D) K F t) = Upper.rawBlend G.H j t/(∑ k,Upper.rawBlend G.H k t) := by
  rw [clockWeight,clockPhase,ClockSignal.read_time]
  simpa only [signals,G.blend_eq _ ht] using G.normalizedBlend_spec.1 j t

end PredictiveMemory.Cubic.Schedule.Grid
