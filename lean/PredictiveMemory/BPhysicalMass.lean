import PredictiveMemory.BPhysicalSpans
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The remaining integrations in the first uniform score comparison.
The internal label boxes contribute powers of the two span lengths. The
delay and smoothing kernels are charged once each in absolute mass. -/

noncomputable section
open Real MeasureTheory Set Filter
namespace PredictiveMemory.BPhysical

def spanEnvelope (m : ℕ) (q : ℝ) : ℝ := q^m * exp (-q/2)

def spanMass (m : ℕ) : ℝ := ∫ q in Ioi (0:ℝ), spanEnvelope m q

private theorem envelope_nonneg (m : ℕ) {q : ℝ} (hq : 0 ≤ q) : 0 ≤ spanEnvelope m q := by
  unfold spanEnvelope
  positivity

private theorem envelope_int (m : ℕ) : IntegrableOn (spanEnvelope m) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(m:ℝ)) (p:=1) (b:=1/2)
    (by linarith [Nat.cast_nonneg (α:=ℝ) m]) le_rfl (by norm_num)
  apply h.congr_fun _ measurableSet_Ioi
  intro q _
  simp only [spanEnvelope,Real.rpow_one,Real.rpow_natCast]
  congr 2
  ring

theorem spanMass_nonneg (m : ℕ) : 0 ≤ spanMass m :=
  setIntegral_nonneg measurableSet_Ioi (fun _ hq => envelope_nonneg m (le_of_lt hq))

theorem spanEnvelope_mass (m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ q in (0:ℝ)..s, spanEnvelope m q) ≤ spanMass m := by
  rw [intervalIntegral.integral_of_le hs]
  apply setIntegral_mono_set (envelope_int m)
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with q hq
    exact envelope_nonneg m (le_of_lt hq)
  · exact Filter.Eventually.of_forall fun q hq => hq.1

private theorem lag_mass {f k : ℝ → ℝ} {t C M : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t) (hk : Continuous k) (hC : 0 ≤ C)
    (hbound : ∀ q ∈ Icc (0:ℝ) t, |f q| ≤ C*k (t-q)) (hM : (∫ q in (0:ℝ)..t, k q) ≤ M) :
    |∫ q in (0:ℝ)..t,f q| ≤ C*M := by
  apply (intervalIntegral.abs_integral_le_integral_abs ht).trans
  apply (intervalIntegral.integral_mono_on ht hf.abs
    (f:=fun q => |f q|) (g:=fun q => C*k (t-q))
    ((continuous_const.mul (hk.comp (continuous_const.sub continuous_id))).intervalIntegrable ..) hbound).trans
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_left (fun q => k q)]
  simp only [sub_self,sub_zero]
  exact mul_le_mul_of_nonneg_left hM hC

namespace LeafError

/-- The error left after integrating internal labels, retaining the four
outer times in order write start, write end, read start, read end. -/
abbrev BoxError := ℝ → ℝ → ℝ → ℝ → ℝ

def write (F : BoxError) (tw rr tr : ℝ) := ∫ rw in (0:ℝ)..tw, F rw tw rr tr

def delay (K : ℝ → ℝ) (F : BoxError) (rr tr : ℝ) :=
  ∫ tw in (0:ℝ)..rr, K (rr-tw) * write F tw rr tr

def read (K : ℝ → ℝ) (F : BoxError) (tr : ℝ) :=
  ∫ rr in (0:ℝ)..tr, delay K F rr tr

def value (κ K : ℝ → ℝ) (F : BoxError) (t : ℝ) :=
  ∫ tr in (0:ℝ)..t, κ (t-tr)*read K F tr

/-- Integrability is required at every stage of the iterated score. -/
structure IntegrableThrough (κ K : ℝ → ℝ) (F : BoxError) (t : ℝ) : Prop where
  write : ∀ tw rr tr, 0 ≤ tw → tw ≤ rr → rr ≤ tr → tr ≤ t → IntervalIntegrable (fun rw => F rw tw rr tr) volume 0 tw
  delay : ∀ rr tr, 0 ≤ rr → rr ≤ tr → tr ≤ t → IntervalIntegrable (fun tw => K (rr-tw) * LeafError.write F tw rr tr) volume 0 rr
  read : ∀ tr, 0 ≤ tr → tr ≤ t → IntervalIntegrable (fun rr => LeafError.delay K F rr tr) volume 0 tr
  value : IntervalIntegrable (fun tr => κ (t-tr) * LeafError.read K F tr) volume 0 t

/-- Integrate the physical-minus-ideal box error with no growth in the
observation time. The two copies of `spanMass` account for the two
independent sets of internal labels. -/
theorem bound (κ K : ℝ → ℝ) (F : BoxError) (m : ℕ) {δ t K₁ κ₁ : ℝ}
    (hδ : 0 ≤ δ) (ht : 0 ≤ t) (hK : Continuous K) (hκ : Continuous κ)
    (hints : IntegrableThrough κ K F t)
    (hK₁ : ∀ s, 0 ≤ s → (∫ q in (0:ℝ)..s, |K q|) ≤ K₁)
    (hκ₁ : ∀ s, 0 ≤ s → (∫ q in (0:ℝ)..s, |κ q|) ≤ κ₁)
    (hbox : ∀ rw tw rr tr, 0 ≤ rw → rw ≤ tw → tw ≤ rr → rr ≤ tr → tr ≤ t →
      |F rw tw rr tr| ≤ δ * spanEnvelope m (tw-rw) * spanEnvelope m (tr-rr)) :
    |value κ K F t| ≤ δ*(spanMass m)^2*K₁*κ₁ := by
  have hmass := spanMass_nonneg m
  have hKe : 0 ≤ K₁ := by simpa using hK₁ 0 le_rfl
  have envC : Continuous (spanEnvelope m) := by unfold spanEnvelope; fun_prop
  have hw (tw rr tr : ℝ) (htw : 0 ≤ tw) (hw : tw ≤ rr) (hr : rr ≤ tr) (htr : tr ≤ t) :
      |write F tw rr tr| ≤ (δ*spanEnvelope m (tr-rr))*spanMass m := by
    apply lag_mass htw (hints.write _ _ _ htw hw hr htr) envC
      (mul_nonneg hδ (envelope_nonneg m (sub_nonneg.mpr hr))) _ (spanEnvelope_mass m htw)
    intro rw h
    simpa only [mul_right_comm δ] using hbox rw tw rr tr h.1 h.2 hw hr htr
  have hd (rr tr : ℝ) (hrr : 0 ≤ rr) (hr : rr ≤ tr) (htr : tr ≤ t) :
      |delay K F rr tr| ≤ ((δ*spanEnvelope m (tr-rr))*spanMass m)*K₁ := by
    apply lag_mass hrr (hints.delay _ _ hrr hr htr) hK.abs
      (mul_nonneg (mul_nonneg hδ (envelope_nonneg m (sub_nonneg.mpr hr))) hmass) _ (hK₁ rr hrr)
    intro tw h
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hw tw rr tr h.1 h.2 hr htr) (abs_nonneg _)
  have hr (tr : ℝ) (htr : 0 ≤ tr) (hT : tr ≤ t) :
      |read K F tr| ≤ (δ*spanMass m*K₁)*spanMass m := by
    apply lag_mass htr (hints.read tr htr hT) envC (by positivity) _ (spanEnvelope_mass m htr)
    intro rr h
    apply (hd rr tr h.1 h.2 hT).trans_eq
    ring
  apply (lag_mass ht hints.value hκ.abs (show 0 ≤ δ*spanMass m*K₁*spanMass m by positivity) _ (hκ₁ t ht)).trans_eq
  · ring
  · intro tr h
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hr tr h.1 h.2) (abs_nonneg _)

end LeafError
end PredictiveMemory.BPhysical
