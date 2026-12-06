import PredictiveMemory.UpperCell
import PredictiveMemory.LowerPulseFlow

noncomputable section
open Set MeasureTheory Filter
open scoped NNReal
namespace PredictiveMemory.Upper

def shiftRaw {m : ℕ} (u : Input m) (a : ℝ) : RawInput m :=
  ⟨fun s => (inputRep u).val (s+a),(inputRep u).property.comp (measurable_id.add measurable_const)⟩
def shiftInput {m : ℕ} (u : Input m) (a : ℝ) := inputOf (shiftRaw u a)

theorem concat_shift {m : ℕ} (u : Input m) (a : ℝ≥0) :
    concat a (historyOf a u) (shiftInput u a) = u := by
  have h₁ : (pastRep (historyOf a u)).val =ᵐ[volume.restrict (Icc 0 (a:ℝ))] (inputRep u).val :=
    Quotient.mk_out (s:=inputSetoid m _) _
  have h₂ : (inputRep (shiftInput u a)).val =ᵐ[volume.restrict (Ici 0)] (shiftRaw u a).val :=
    Quotient.mk_out (s:=inputSetoid m _) _
  rw [Filter.EventuallyEq,ae_restrict_iff' measurableSet_Icc] at h₁
  rw [Filter.EventuallyEq,ae_restrict_iff' measurableSet_Ici] at h₂
  have hs := (measurePreserving_add_right (volume : Measure ℝ) (-(a:ℝ))).quasiMeasurePreserving.tendsto_ae h₂
  apply Eq.trans _ (Quotient.out_eq u)
  apply Quotient.sound
  change (concatRaw a (historyOf a u) (shiftInput u a)).val =ᵐ[volume.restrict (Ici 0)] (inputRep u).val
  rw [Filter.EventuallyEq,ae_restrict_iff' measurableSet_Ici]
  filter_upwards [h₁,hs] with s hp hf h0
  by_cases he : s < (a:ℝ)
  · simpa [concatRaw,Set.piecewise,he] using hp ⟨h0,he.le⟩
  · specialize hf (show 0 ≤ s + -(a:ℝ) by linarith)
    simpa [concatRaw,Set.piecewise,he,sub_eq_add_neg,shiftRaw] using hf

theorem physical_step {n m : ℕ} (U : NormalizedUnit n m) (u : Input m) (a t : ℝ≥0) :
    let x := U.trajectory 0 (zero_mem_cube n) u
    ∃ h : x a ∈ cube n, x (a+t) = U.trajectory (x a) h (shiftInput u a) t := by
  have hc := LowerPulse.concat_at_cut U a (historyOf a u) (shiftInput u a)
  have hf := LowerPulse.concat_state U a (historyOf a u) (shiftInput u a) t
  rw [concat_shift] at hc hf
  dsimp only
  have h := U.invariant u _ a (by rw [U.initial]; exact zero_mem_cube n) (U.solves 0 (zero_mem_cube n) u a)
  have eqc : (⟨U.trajectory 0 (zero_mem_cube n) u a,h⟩ : Control n) =
      ⟨LowerPulse.reached U (historyOf a u),LowerPulse.reached_mem U _⟩ := Subtype.ext hc
  exact ⟨h,hf.trans (congrArg (fun z : Control n => U.trajectory z.val z.property (shiftInput u a) t) eqc).symm⟩

/-- An ideal record started on a cell's left edge solves the record equation
on the absolute clock, with exactly the actual measurable input on that cell. -/
theorem shifted_onCell {r m : ℕ} (F : State r → Control m → State r) (u : Input m)
    {a b : ℝ} (hab : a ≤ b) {x : ℝ → State r} (hs : Solves F (shiftInput u a) x) :
    OnCell (fun s => x (s-a)) (fun s => F (x (s-a)) ((inputRep u).val s)) a b := by
  let f := fun s => F (x s) ((shiftRaw u a).val s)
  have hmem : MapsTo (fun s : ℝ => s-a) (Icc a b) (Icc 0 (b-a)) := fun t ht =>
    ⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 _⟩
  have hf (t : ℝ) (ht : a ≤ t) := LowerPulse.raw_increment (w:=shiftRaw u a) hs le_rfl (sub_nonneg.mpr ht)
  have hfi : IntervalIntegrable (fun s => f (s-a)) volume a b := by
    have hi : IntervalIntegrable f volume 0 (b-a) := (hf b hab).1
    convert hi.comp_add_right (-a) using 1 <;> simp [sub_eq_add_neg]
  have he (s : ℝ) : f (s-a) = F (x (s-a)) ((inputRep u).val s) := by simp [f,shiftRaw]
  refine ⟨(Replay.solves_continuousOn (hs ⟨b-a,sub_nonneg.mpr hab⟩)).comp
    (f:=fun s : ℝ => s-a) (by fun_prop) hmem,hfi.congr (fun s _ => he s),?_⟩
  intro t ht
  simp only [sub_self]
  rw [← intervalIntegral.integral_congr (fun s _ => he s)]
  have ht' := (hf t ht.1).2
  simpa only [sub_eq_add_neg,intervalIntegral.integral_comp_add_right,add_neg_cancel] using ht'

end PredictiveMemory.Upper
