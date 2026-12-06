import PredictiveMemory.Model
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-! Adaptive accumulation of a writing Gram matrix. The predicate on the list
of reserved intervals can encode a joint pulse history. Each new direction is
tested from a history already constructed. -/
noncomputable section
open Matrix
open scoped Matrix
namespace PredictiveMemory.LowerPulse

private theorem inverse_cauchy {M : ℕ} {H : Matrix (Fin M) (Fin M) ℝ}
    (hH : H.PosDef) (a w : State M) :
    (a ⬝ᵥ w)^2 ≤ (a ⬝ᵥ H *ᵥ a) * (w ⬝ᵥ H⁻¹ *ᵥ w) := by
  letI := H.toSeminormedAddCommGroup hH.posSemidef
  letI := H.toInnerProductSpace hH.posSemidef
  have h := real_inner_mul_inner_self_le a (H⁻¹ *ᵥ w)
  change ((H *ᵥ (H⁻¹ *ᵥ w)) ⬝ᵥ star a) * ((H *ᵥ (H⁻¹ *ᵥ w)) ⬝ᵥ star a) ≤
    ((H *ᵥ a) ⬝ᵥ star a) * ((H *ᵥ (H⁻¹ *ᵥ w)) ⬝ᵥ star (H⁻¹ *ᵥ w)) at h
  have hh : H *ᵥ (H⁻¹ *ᵥ w) = w := by
    rw [mulVec_mulVec, mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hH.det_pos.ne'), one_mulVec]
  simpa only [hh,star_trivial,pow_two,dotProduct_comm a w,dotProduct_comm a (H *ᵥ a)] using h

private theorem det_update {M : ℕ} {H : Matrix (Fin M) (Fin M) ℝ}
    (hH : H.PosDef) (w : State M) :
    (H + vecMulVec w w).det = H.det * (1 + w ⬝ᵥ H⁻¹ *ᵥ w) := by
  rw [vecMulVec_eq Unit, det_add_replicateCol_mul_replicateRow
    (isUnit_iff_ne_zero.mpr hH.det_pos.ne'),det_unique (n:=Unit),Matrix.mul_assoc,← replicateCol_mulVec]
  simp

private theorem det_le_trace_pow {M : ℕ} {H : Matrix (Fin M) (Fin M) ℝ}
    (hH : H.PosDef) : H.det ≤ H.trace ^ M := by
  rw [hH.1.det_eq_prod_eigenvalues, hH.1.trace_eq_sum_eigenvalues]
  calc
    _ ≤ ∏ _ : Fin M, (∑ j, hH.1.eigenvalues j) := by
      apply Finset.prod_le_prod
      · intro i _; exact (hH.eigenvalues_pos i).le
      · intro i _; exact Finset.single_le_sum (fun j _ => (hH.eigenvalues_pos j).le) (Finset.mem_univ i)
    _ = _ := by simp

def writingGram {M : ℕ} (level : ℝ) : List (State M) → Matrix (Fin M) (Fin M) ℝ
  | [] => level • 1
  | w :: ws => writingGram level ws + vecMulVec w w

theorem writingGram_pos {M : ℕ} {level : ℝ} (hlevel : 0 < level) (ws : List (State M)) :
    (writingGram level ws).PosDef := by
  induction ws with
  | nil => exact Matrix.PosDef.one.smul hlevel
  | cons w ws ih =>
    exact ih.add_posSemidef (by simpa using Matrix.posSemidef_vecMulVec_self_star w)

def writingEnergy {M : ℕ} (a : State M) (ws : List (State M)) : ℝ :=
  (ws.map (fun w => (a ⬝ᵥ w)^2)).sum

theorem writingGram_energy {M : ℕ} (level : ℝ) (ws : List (State M)) (a : State M) :
    a ⬝ᵥ ((writingGram level ws) *ᵥ a) = level * (a ⬝ᵥ a) + writingEnergy a ws := by
  induction ws with
  | nil => simp [writingGram,writingEnergy, smul_mulVec, dotProduct_smul, smul_eq_mul]
  | cons w ws ih =>
    rw [writingGram,add_mulVec,dotProduct_add,ih,vecMulVec_mulVec,dotProduct_smul]
    simp only [writingEnergy,List.map_cons,List.sum_cons,op_smul_eq_mul,dotProduct_comm w a]
    ring

private theorem trace_bound {M : ℕ} (level B : ℝ) (ws : List (State M))
    (hb : ∀ w ∈ ws, w ⬝ᵥ w ≤ B) :
    (writingGram level ws).trace ≤ level*M + ws.length*B := by
  induction ws with
  | nil => simp [writingGram]
  | cons w ws ih =>
    rw [writingGram,trace_add,trace_vecMulVec]
    have h := ih (fun w hw => hb w (List.mem_cons_of_mem _ hw))
    have hw := hb w (List.mem_cons_self ..)
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

/-- An explicit length cap. Its dependence on reciprocal gain is logarithmic,
so the exponential duration budget for the schedule survives. -/
def testBudget (M : ℕ) (level B : ℝ) : ℕ :=
  M * ⌈2 * (Real.log ((M:ℝ)*(1+B/level))+2)⌉₊

theorem testBudget_forces_stop {M : ℕ} (hM : 0 < M) {level B : ℝ}
    (hl : 0 < level) (hB : 0 ≤ B) :
    let J := testBudget M level B
    (level*M+(J:ℝ)*B)^M < 3^J * level^M := by
  let A := (M:ℝ)*(1+B/level)
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hA : 1 ≤ A := by dsimp [A]; nlinarith [div_nonneg hB hl.le,mul_nonneg (sub_nonneg.mpr hm) (div_nonneg hB hl.le)]
  have hlog := Real.log_nonneg hA
  let s := ⌈2*(Real.log A+2)⌉₊
  have hs : 2*(Real.log A+2) ≤ (s:ℝ) := Nat.le_ceil _
  have hs1 : 1 ≤ (s:ℝ) := by linarith
  have hs0 : (0:ℝ) < s := by linarith
  have hlog2 : Real.log 2 < 1 := by
    exact (Real.log_lt_iff_lt_exp (by norm_num)).2 (by linarith [Real.exp_one_gt_d9] : (2:ℝ) < Real.exp 1)
  have hlog3 : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).2 Real.exp_one_lt_three
  have hlogs := Real.log_le_sub_one_of_pos (half_pos hs0)
  rw [Real.log_div hs0.ne' (by norm_num)] at hlogs
  have hexp : A*s < (3:ℝ)^s := by
    apply (Real.log_lt_log_iff (mul_pos (by linarith) hs0) (by positivity)).mp
    rw [Real.log_mul (by linarith : A ≠ 0) hs0.ne',Real.log_pow]
    nlinarith [mul_lt_mul_of_pos_left hlog3 hs0]
  have hsmall : level*M+((M:ℝ)*s)*B < (3:ℝ)^s * level := by
    have ha : A*level = (M:ℝ)*(level+B) := by dsimp [A]; field_simp
    have h := mul_lt_mul_of_pos_right hexp hl
    have hm' := mul_le_mul_of_nonneg_left hs1 (mul_nonneg hl.le (Nat.cast_nonneg M))
    calc level*M+((M:ℝ)*s)*B ≤ ((M:ℝ)*(level+B))*s := by nlinarith
         _ = A*s*level := by rw [← ha]; ring
         _ < _ := h
  change (level*M+((M*s:ℕ):ℝ)*B)^M < 3^(M*s)*level^M
  rw [Nat.cast_mul, Nat.mul_comm M s, pow_mul, ← mul_pow]
  exact pow_lt_pow_left₀ hsmall (by positivity) (Nat.ne_of_gt hM)

/-- Termination with a lower frame bound. The pulse oracle chooses an admissible
extension for the direction currently tested. J only needs to satisfy the
displayed numerical determinant bound. -/
theorem adaptive_writing_schedule {M J : ℕ} {level B : ℝ} (hlevel : 0 < level)
    (hist : List (State M) → Prop) (initial : hist [])
    (extend : ∀ ws, hist ws → ws.length < J → ∀ a : State M, a ⬝ᵥ a = 1 →
      ∃ w, hist (w::ws) ∧ w ⬝ᵥ w ≤ B ∧ 4*level ≤ (a ⬝ᵥ w)^2)
    (hstop : (level*M+(J:ℝ)*B)^M < 3^J*level^M) :
    ∃ ws, hist ws ∧ ws.length ≤ J ∧ ∀ a : State M, a ⬝ᵥ a = 1 → level ≤ writingEnergy a ws := by
  by_contra! hn
  have grow : ∀ j ≤ J, ∃ ws : List (State M), hist ws ∧ ws.length = j ∧
      (∀ w ∈ ws, w ⬝ᵥ w ≤ B) ∧ 3^j*level^M ≤ (writingGram level ws).det := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨[],initial,rfl,by simp,by simp [writingGram]⟩
    | succ j ih =>
      intro hj
      obtain ⟨ws,hw,hlen,hwb,hdet⟩ := ih (by omega)
      obtain ⟨a,ha,he⟩ := hn ws hw (by omega)
      obtain ⟨w,hw',hwb',hp⟩ := extend ws hw (by omega) a ha
      let H := writingGram level ws
      have hH : H.PosDef := writingGram_pos hlevel ws
      have he' : a ⬝ᵥ H *ᵥ a < 2*level := by rw [writingGram_energy,ha,mul_one]; linarith
      have hc := inverse_cauchy hH a w
      have hinv : 0 ≤ w ⬝ᵥ H⁻¹ *ᵥ w := by simpa using hH.inv.posSemidef.dotProduct_mulVec_nonneg w
      have hl : 2 ≤ w ⬝ᵥ H⁻¹ *ᵥ w := by
        by_contra! h
        have hup := mul_le_mul_of_nonneg_right he'.le hinv
        have hlt := mul_lt_mul_of_pos_left h (by linarith : 0 < 2*level)
        linarith
      refine ⟨w::ws,hw',by simp [hlen],?_,?_⟩
      · simpa using And.intro hwb' hwb
      · rw [writingGram,det_update hH,pow_succ]
        change 3^j*3*level^M ≤ H.det*(1+w ⬝ᵥ H⁻¹ *ᵥ w)
        nlinarith only [hdet,mul_nonneg hH.det_pos.le (sub_nonneg.mpr hl)]
  obtain ⟨ws,_,hlen,hb,hd⟩ := grow J le_rfl
  have ht := trace_bound level B ws hb
  rw [hlen] at ht
  have hp := writingGram_pos hlevel ws
  have htrace : 0 ≤ (writingGram level ws).trace := by
    rw [hp.1.trace_eq_sum_eigenvalues]
    exact Finset.sum_nonneg fun i _ => (hp.eigenvalues_pos i).le
  exact hstop.not_ge (hd.trans ((det_le_trace_pow hp).trans (pow_le_pow_left₀ htrace ht M)))

end PredictiveMemory.LowerPulse
