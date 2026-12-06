import PredictiveMemory.OrderComparison
import PredictiveMemory.InputChannels
import PredictiveMemory.LowerScale

/-! Reduction of the audited statement to a quantitative update law and a
one-input family of physical experiments. All suprema and individual orders
retain finite natural witnesses. -/
noncomputable section
namespace PredictiveMemory

def UniformOnlineBound (n m : ℕ) : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ < 1 ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
    ∃ q : ℕ, (∀ P : Ensemble n m, onlineOrder P ε ≤ (q:ENat)) ∧
      Real.log (1+(q:ℝ)) ≤ C * benchmark n ε

def IndexedScalarExperiments (n : ℕ) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
    ∃ (P : Ensemble n 1) (N : ℕ) (gain : ℝ),
      A * (k:ℝ)^n ≤ Real.log (1+(N:ℝ)) ∧
      Real.exp (-(B*(k:ℝ)^(2*n+1))) ≤ gain ∧ Nonempty (ObservableSphere P N gain)

private theorem lower_orders_at_every_tolerance {n m : ℕ} (hm : 1 ≤ m)
    (h : IndexedScalarExperiments n) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ δ < 1 ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∃ (P : Ensemble n m) (N : ℕ), c * benchmark n ε ≤ Real.log (1+(N:ℝ)) ∧
        (N:ENat) ≤ staticOrder P ε := by
  obtain ⟨A,B,hA,hB,k₀,hfamily⟩ := h
  obtain ⟨c,δ,hc,hδ,h1,hk⟩ := choose_construction_index n k₀ hA hB
  refine ⟨c,δ,hc,hδ,h1,?_⟩
  intro ε hε hsmall
  obtain ⟨k,hk₀,hgain,hsize⟩ := hk ε hε hsmall
  obtain ⟨P,N,gain,hl,hg,⟨S⟩⟩ := hfamily k hk₀
  let i : Fin m := ⟨0,hm⟩
  exact ⟨Channels.plant i P,N,hsize.trans hl,(Channels.extendSphere i S).order_lower (hgain.trans_le hg)⟩

private theorem finite_log_between {x : ENat} {N q : ℕ} {a b : ℝ}
    (hl : (N:ENat) ≤ x) (hu : x ≤ (q:ENat))
    (ha : a ≤ Real.log (1+(N:ℝ))) (hb : Real.log (1+(q:ℝ)) ≤ b) :
    LogBetween x a b := by
  have he := ENat.coe_toNat ((hu.trans_lt (ENat.coe_lt_top q)).ne)
  have hN : (N:ℝ) ≤ x.toNat := by
    rw [← he] at hl
    exact_mod_cast ENat.coe_le_coe.mp hl
  have hq : (x.toNat:ℝ) ≤ q := by exact_mod_cast ENat.toNat_le_of_le_coe hu
  exact ⟨x.toNat,he.symm,ha.trans (Real.log_le_log (by positivity) (by linarith)),
    (Real.log_le_log (by positivity) (by linarith : 1+(x.toNat:ℝ) ≤ 1+(q:ℝ))).trans hb⟩

/-- These two explicit hypotheses are the upper and lower mathematical
constructions. In particular this is a conditional implication. -/
theorem theoremA_of_bounds
    (upper : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → UniformOnlineBound n m)
    (lower : ∀ n : ℕ, 1 ≤ n → IndexedScalarExperiments n) : TheoremA := by
  constructor
  · intro n m hn hm
    obtain ⟨C,δu,hC,hu0,hu1,hu⟩ := upper n m hn hm
    obtain ⟨c,δl,hc,hl0,_,hl⟩ := lower_orders_at_every_tolerance hm (lower n hn)
    refine ⟨c,C,min δu δl,hc,hC,lt_min hu0 hl0,(min_le_left _ _).trans_lt hu1,?_⟩
    intro ε he hs
    obtain ⟨q,hq,hlogq⟩ := hu ε he (hs.trans_le (min_le_left _ _))
    obtain ⟨P,N,hlogN,hN⟩ := hl ε he (hs.trans_le (min_le_right _ _))
    have hsR : staticSup n m ε ≤ onlineSup n m ε :=
      iSup_mono fun U => staticOrder_le_onlineOrder U ε
    have hrq : onlineSup n m ε ≤ (q:ENat) := iSup_le hq
    have hNs : (N:ENat) ≤ staticSup n m ε := hN.trans (le_iSup (fun U : Ensemble n m => staticOrder U ε) P)
    exact ⟨finite_log_between hNs (hsR.trans hrq) hlogN hlogq,
      finite_log_between (hNs.trans hsR) hrq hlogN hlogq⟩
  · intro n hn
    obtain ⟨C,δu,_,hu0,hu1,hu⟩ := upper n 1 hn le_rfl
    obtain ⟨c,δl,hc,hl0,_,hl⟩ := lower_orders_at_every_tolerance le_rfl (lower n hn)
    refine ⟨c,min δu δl,hc,lt_min hu0 hl0,(min_le_left _ _).trans_lt hu1,?_⟩
    intro ε he hs
    obtain ⟨q,hq,hlogq⟩ := hu ε he (hs.trans_le (min_le_left _ _))
    obtain ⟨P,N,hlogN,hN⟩ := hl ε he (hs.trans_le (min_le_right _ _))
    have hsr := staticOrder_le_onlineOrder P ε
    obtain ⟨s,hes,hls,_⟩ := finite_log_between hN (hsr.trans (hq P)) hlogN hlogq
    obtain ⟨r,her,hlr,_⟩ := finite_log_between (hN.trans hsr) (hq P) hlogN hlogq
    exact ⟨P,s,r,hes,her,hls,hlr⟩

end PredictiveMemory
