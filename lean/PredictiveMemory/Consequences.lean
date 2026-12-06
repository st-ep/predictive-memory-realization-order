import PredictiveMemory.Statements
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Order-theoretic and parameter-selection steps for Section 3.
The physical replay and kernel estimates in `RoundEstimates` appear as
explicit theorem hypotheses in the last two reductions. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace PredictiveMemory

theorem memoryOrder_eq_find {F : ℕ → Prop} (h : ∃ k, F k) [DecidablePred F] :
    memoryOrder F = (Nat.find h : ENat) := by
  apply le_antisymm
  · exact sInf_le ⟨Nat.find h, Nat.find_spec h, rfl⟩
  · apply le_sInf
    rintro _ ⟨k, hk, rfl⟩
    exact ENat.coe_le_coe.mpr (Nat.find_min' h hk)

theorem StaticFeasible.mono {n m s : ℕ} {P : Ensemble n m} {ε δ : ℝ}
    (h : StaticFeasible P ε s) (hεδ : ε ≤ δ) : StaticFeasible P δ s := by
  obtain ⟨E, D, hE, hD, he⟩ := h
  exact ⟨E, D, hE, hD, fun T a v t => (he T a v t).trans hεδ⟩

theorem OnlineFeasible.mono {n m r : ℕ} {P : Ensemble n m} {ε δ : ℝ}
    (h : OnlineFeasible P ε r) (hεδ : ε ≤ δ) : OnlineFeasible P δ r := by
  obtain ⟨Z, he⟩ := h
  exact ⟨Z, fun u t => (he u t).trans hεδ⟩

/-- At any one elapsed time and common future, a point code gives the same
answer for all cuts and histories. -/
theorem zero_code_diameter {n m : ℕ} {P : Ensemble n m} {ε : ℝ}
    (h : StaticFeasible P ε 0) (T S : ℝ≥0) (a : Past m T) (b : Past m S)
    (v : Input m) (t : ℝ≥0) :
    |cutOutput P T a v t - cutOutput P S b v t| ≤ 2 * ε := by
  obtain ⟨E, D, _, _, he⟩ := h
  have ha := abs_le.mp (he T a v t)
  have hb := abs_le.mp (he S b v t)
  rw [show E S b = E T a from Subsingleton.elim _ _] at hb
  exact abs_le.mpr ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩

theorem staticOrder_eq_one {n m : ℕ} {P : Ensemble n m} {ε : ℝ}
    (h1 : StaticFeasible P ε 1) (h0 : ¬ StaticFeasible P ε 0) :
    staticOrder P ε = 1 := by
  classical
  let hex : ∃ s, StaticFeasible P ε s := ⟨1, h1⟩
  have hu : Nat.find hex ≤ 1 := Nat.find_min' hex h1
  have hl : Nat.find hex ≠ 0 := fun e => h0 (e ▸ Nat.find_spec hex)
  have he : Nat.find hex = 1 := by omega
  change memoryOrder _ = _
  rw [memoryOrder_eq_find hex, he]
  rfl

/-- Restrict an actual infinite input to the outgoing observer's past. -/
def historyOf {m : ℕ} (T : ℝ≥0) (u : Input m) : Past m T :=
  pastOf T (inputRep u)

theorem concat_history_ae {m : ℕ} (T : ℝ≥0) (u v : Input m) :
    (inputRep (concat T (historyOf T u) v)).val =ᵐ[volume.restrict (Icc 0 (T : ℝ))]
      (inputRep u).val := by
  let a := historyOf T u
  have hraw : (inputRep (concat T a v)).val =ᵐ[volume.restrict (Ici (0 : ℝ))]
      (concatRaw T a v).val := Quotient.mk_out (s := inputSetoid m _) _
  have hpast : (pastRep a).val =ᵐ[volume.restrict (Icc (0 : ℝ) T)]
      (inputRep u).val := Quotient.mk_out (s := inputSetoid m _) _
  have hfull := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Ici_self : Icc 0 (T : ℝ) ⊆ _) hraw
  have htime : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T), s < (T : ℝ) := by
    rw [← restrict_Ico_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ico (a := 0) (b := (T : ℝ)))] with s hs using hs.2
  filter_upwards [hfull, hpast, htime] with s hs ha ht
  exact hs.trans (by simpa [concatRaw, Set.piecewise, ht] using ha)

theorem SolvesThrough.congr_input {n m : ℕ} {F : State n → Control m → State n}
    {u v : Input m} {x : ℝ → State n} {T : ℝ≥0} (hx : SolvesThrough F u x T)
    (he : (inputRep u).val =ᵐ[volume.restrict (Icc (0 : ℝ) T)] (inputRep v).val) :
    SolvesThrough F v x T := by
  intro t ht
  have h := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) he
  have hf : (fun s => F (x s) ((inputRep u).val s)) =ᵐ[volume.restrict (Icc 0 t)]
      (fun s => F (x s) ((inputRep v).val s)) := h.mono fun s hs => congrArg (F (x s)) hs
  exact ⟨(hx t ht).1.congr_fun_ae hf, (hx t ht).2.trans (congrArg _ (integral_congr_ae hf))⟩

private theorem eq_of_euclideanDist_nonpos {n : ℕ} {x y : State n}
    (h : euclideanDist x y ≤ 0) : x = y := by
  funext i
  by_contra he
  have hi : 0 < (x i - y i)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr he)
  have hs : (x i - y i)^2 ≤ ∑ j, (x j - y j)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j - y j)) (Finset.mem_univ i)
  exact (Real.sqrt_pos.2 (hi.trans_le hs)).not_ge h

theorem output_congr_prefix {n m : ℕ} (P : Ensemble n m) {u v : Input m} (T : ℝ≥0)
    (he : (inputRep u).val =ᵐ[volume.restrict (Icc (0 : ℝ) T)] (inputRep v).val) :
    output P u T = output P v T := by
  apply Finset.sum_congr rfl
  intro i _
  let U := P.unit i
  let X := U.trajectory 0 (zero_mem_cube n) u
  let Y := U.trajectory 0 (zero_mem_cube n) v
  have hx : X 0 = 0 := U.initial _ _ _
  have hy : Y 0 = 0 := U.initial _ _ _
  have h := U.contracts u X Y 0 T (zero_le _) (hx ▸ zero_mem_cube n)
    (hy ▸ zero_mem_cube n) (U.solves _ _ u T) ((U.solves _ _ v T).congr_input he.symm)
  change euclideanDist (X T) (Y T) ≤ _ * euclideanDist (X 0) (Y 0) at h
  rw [hx, hy, show euclideanDist (0 : State n) 0 = 0 by simp [euclideanDist], mul_zero] at h
  change P.weight i * U.readout (X T) = P.weight i * U.readout (Y T)
  rw [eq_of_euclideanDist_nonpos h]

theorem cutOutput_history_zero {n m : ℕ} (P : Ensemble n m) (T : ℝ≥0) (u v : Input m) :
    cutOutput P T (historyOf T u) v 0 = output P u T := by
  simpa [cutOutput] using output_congr_prefix P T (concat_history_ae T u v)

theorem output_zero_time {n m : ℕ} (P : Ensemble n m) (u : Input m) : output P u 0 = 0 := by
  simp [output, NormalizedUnit.initial, NormalizedUnit.readout_rest]

/-- A fixed zero future supplies a single decoder value for the point code.
Conversely a constant can serve as the entire encoder/decoder scheme. -/
theorem staticFeasible_zero_iff_constant {n m : ℕ} (P : Ensemble n m) (ε : ℝ) :
    StaticFeasible P ε 0 ↔ ∃ q : ℝ, ∀ u t, |q - output P u t| ≤ ε := by
  constructor
  · rintro ⟨E, D, _, _, he⟩
    let v : Input m := inputOf ⟨fun _ => ⟨0, zero_mem_cube m⟩, measurable_const⟩
    refine ⟨D 0 v 0, fun u t => ?_⟩
    have hv := he t (historyOf t u) v 0
    rwa [cutOutput_history_zero, (Subsingleton.elim (E t (historyOf t u)) 0)] at hv
  · rintro ⟨q, hq⟩
    refine ⟨fun _ _ => 0, fun _ _ _ => q, ?_, fun _ _ => continuousOn_const, ?_⟩
    · exact fun _ _ _ h => ⟨1, zero_lt_one, fun _ _ => by simpa using h⟩
    · exact fun T a v t => hq (concat T a v) (T + t)

/-- Since every trajectory starts with zero output, any positive peak larger
than twice the tolerance rules out dimension zero, even when the supremum
is approached only in the limit. -/
theorem no_zero_code_of_peak {n m : ℕ} {P : Ensemble n m} {ρ ε : ℝ}
    (hp : IsPeak P ρ) (hε : 2 * ε < ρ) : ¬ StaticFeasible P ε 0 := by
  intro h
  apply hε.not_ge
  apply hp.2
  rintro z ⟨u, t, rfl⟩
  have hdiam := zero_code_diameter h t 0 (historyOf t u) (historyOf 0 u) u 0
  simpa [cutOutput_history_zero, output_zero_time] using hdiam

/-- A collision at one observation time bounds the physical output gap
for every predictor that meets the uniform error requirement. -/
theorem collision_diameter {n m r : ℕ} (P : Ensemble n m) (ε : ℝ)
    (Z : Predictor r m)
    (h : ∀ u (t : ℝ≥0), |Z.readout (Z.trajectory u t) - output P u t| ≤ ε)
    (u v : Input m) (t : ℝ≥0) (he : Z.trajectory u t = Z.trajectory v t) :
    |output P u t - output P v t| ≤ 2 * ε := by
  have hu := abs_le.mp (h u t)
  have hv := abs_le.mp (h v t)
  rw [he] at hu
  exact abs_le.mpr ⟨by linarith [hu.2, hv.1], by linarith [hu.1, hv.2]⟩

/-- Inputs to the parameter choices. The peak is supplied by the constant-one
experiment and the global bound. The replay uses genuine physical outputs from rest at the common time 1. -/
structure RoundEstimates (R d : ℕ) (P : Ensemble 2 1) (γ : ℝ) : Prop where
  positive : 0 < γ
  bounded : γ ≤ 1
  peak : IsPeak P γ
  handoff : StaticFeasible P (γ / (2 * (R : ℝ))) 1
  exact_predictor : ∃ r, OnlineFeasible P 0 r
  replay : ∀ r : ℕ, r < d → ∀ Z : Predictor r 1, ∃ u v : Input 1,
    Z.trajectory u 1 = Z.trajectory v 1 ∧ γ / 8 < |output P u 1 - output P v 1|

theorem RoundEstimates.handoff_one {R d : ℕ} {P : Ensemble 2 1} {γ ε : ℝ}
    (h : RoundEstimates R d P γ) (hc : γ / (2 * (R : ℝ)) ≤ ε)
    (hs : 2 * ε < γ) : staticOrder P ε = 1 := by
  exact staticOrder_eq_one (h.handoff.mono hc) (no_zero_code_of_peak h.peak hs)

theorem RoundEstimates.online_lower {R d : ℕ} {P : Ensemble 2 1} {γ ε : ℝ}
    (h : RoundEstimates R d P γ) (he : 0 ≤ ε) (hs : 2 * ε ≤ γ / 8) :
    FiniteOnlineAtLeast P ε d := by
  classical
  obtain ⟨r, hr⟩ := h.exact_predictor
  let hex : ∃ k, OnlineFeasible P ε k := ⟨r, hr.mono he⟩
  refine ⟨Nat.find hex, memoryOrder_eq_find hex, ?_⟩
  by_contra! hlow
  obtain ⟨Z, hZ⟩ := Nat.find_spec hex
  obtain ⟨u, v, hstate, hgap⟩ := h.replay _ hlow Z
  exact (not_lt_of_ge ((collision_diameter P ε Z hZ u v 1 hstate).trans hs)) hgap

def HasRoundPlants : Prop :=
  ∀ R d : ℕ, 0 < R → 0 < d → ∃ (P : Ensemble 2 1) (γ : ℝ), RoundEstimates R d P γ

theorem fixedRatio_of_roundPlants (h : HasRoundPlants) : FixedRatioClause := by
  intro d
  obtain ⟨P, γ, hP⟩ := h 4096 (d + 1) (by decide) (by omega)
  have hp := hP.positive
  refine ⟨P, γ, hp, hP.peak, hP.handoff_one ?_ (by linarith), ?_⟩
  · norm_num
    linarith
  · obtain ⟨k, hk, hd⟩ := hP.online_lower (ε := γ / 32) (by positivity) (by linarith)
    exact ⟨k, hk, by omega⟩

/-- R=(d+1)^2 and ε=γ/(32(d+1)), with a harmless index shift to start
the sequence at zero. Only the eventual index bound depends on c. -/
theorem twoState_of_roundPlants (h : HasRoundPlants) : TwoStateClause := by
  classical
  choose P γ hp using fun d : ℕ => h ((d + 1)^2) (d + 1) (by positivity) (by omega)
  let ε : ℕ → ℝ := fun d => γ d / (32 * (d + 1 : ℝ))
  have pos (d : ℕ) : 0 < ε d := div_pos (hp d).positive (by positivity)
  refine ⟨P, ε, pos, ?_, ?_, ?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun d => (pos d).le)
    intro d
    change γ d / (32 * ((d : ℝ) + 1)) ≤ 1 / ((d : ℝ) + 1)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_right (hp d).bounded (show 0 ≤ (d : ℝ) + 1 by positivity)]
  · intro d
    have hD : 1 ≤ (d : ℝ) + 1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg d)
    have bound : 2 * ε d ≤ γ d / 8 := by
      change 2 * (γ d / (32 * ((d : ℝ) + 1))) ≤ γ d / 8
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
      nlinarith [mul_le_mul_of_nonneg_left hD (hp d).positive.le, (hp d).positive]
    obtain ⟨k, hk, hd⟩ := (hp d).online_lower (pos d).le bound
    exact ⟨k, hk, by omega⟩
  · intro c hc
    obtain ⟨N, hN⟩ := exists_nat_gt (max (16 / c) (c / 16))
    filter_upwards [eventually_ge_atTop N] with d hd
    have hd' : (N : ℝ) ≤ d := by exact_mod_cast hd
    have hD : 0 < (d : ℝ) + 1 := by positivity
    have h1 : 16 ≤ c * ((d : ℝ) + 1) := by
      have hh : 16 / c < (d : ℝ) + 1 := by
        linarith [le_max_left (16 / c) (c / 16)]
      linarith [(div_lt_iff₀ hc).1 hh]
    have h2 : c < 16 * ((d : ℝ) + 1) := by
      linarith [le_max_right (16 / c) (c / 16)]
    apply (hp d).handoff_one
    · change γ d / (2 * (((d + 1)^2 : ℕ) : ℝ)) ≤
          c * (γ d / (32 * ((d : ℝ) + 1)))
      push_cast
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      calc
        γ d * (32 * ((d : ℝ) + 1)) = (2 * γ d * (d + 1)) * 16 := by ring
        _ ≤ (2 * γ d * (d + 1)) * (c * (d + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by have := (hp d).positive; positivity)
        _ = _ := by ring
    · change 2 * (c * (γ d / (32 * ((d : ℝ) + 1)))) < γ d
      rw [← mul_div_assoc, ← mul_div_assoc]
      apply (div_lt_iff₀ (by positivity)).2
      nlinarith [mul_lt_mul_of_pos_right h2 (hp d).positive]

end PredictiveMemory
