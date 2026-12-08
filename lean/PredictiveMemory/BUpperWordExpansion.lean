import PredictiveMemory.BUpperRecorderWords

/-! Exact finite chronological expansion with the earliest time retained in
the terminal factor. This is the ordering of the predictor's word registers. -/
noncomputable section
open Set MeasureTheory Metric Finset
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

theorem wordMoment_append (u : RawInput 1) (M : ℝ → ℝ) (a : ℝ) (v w : List (Fin 3)) :
    wordMoment u M a (v++w) = wordMoment u (wordMoment u M a w) a v := by
  induction v with
  | nil => rfl
  | cons j v h => simp only [List.cons_append,wordMoment,h]

theorem wordMoment_congr (u : RawInput 1) {M N : ℝ → ℝ} {a b : ℝ} (H : EqOn M N (Icc a b))
    (v : List (Fin 3)) : EqOn (wordMoment u M a v) (wordMoment u N a v) (Icc a b) := by
  induction v with
  | nil => exact H
  | cons j v ih =>
    intro t ht
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro s hs
    simp only [ih ⟨hs.1,hs.2.trans ht.2⟩]

theorem wordMoment_scale (u : RawInput 1) (M : ℝ → ℝ) (a c : ℝ) (w : List (Fin 3)) :
    wordMoment u (fun s => c*M s) a w = fun t => c * wordMoment u M a w t := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    funext t
    simp only [wordMoment,ih,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    ring

theorem with_letter_integrable (u : RawInput 1) {M : ℝ → ℝ} (j : Fin 3) {a b : ℝ}
    (h : IntervalIntegrable M volume a b) : IntervalIntegrable (fun t => signedLetter j (u.val t)*M t) volume a b := by
  have hv := ((signedLetter_lipschitz j).continuous.measurable.comp u.property).aestronglyMeasurable (μ:=volume)
  constructor <;> apply Integrable.bdd_mul (c:=1) (by first | exact h.1 | exact h.2) hv.restrict
    (.of_forall fun s => by change |signedLetter j (u.val s)| ≤ 1; rw [abs_of_nonneg (signedLetter_bounds j _).1]; exact (signedLetter_bounds j _).2)

theorem wordMoment_add (u : RawInput 1) (M N : ℝ → ℝ)
    (hM : ∀ a b, IntervalIntegrable M volume a b) (hN : ∀ a b, IntervalIntegrable N volume a b)
    (a : ℝ) (w : List (Fin 3)) :
    wordMoment u (fun s => M s+N s) a w = fun t => wordMoment u M a w t + wordMoment u N a w t := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    funext t
    simp only [wordMoment,ih,mul_add]
    exact intervalIntegral.integral_add
      (with_letter_integrable u j (wordMoment_integrable u hM a w a t))
      (with_letter_integrable u j (wordMoment_integrable u hN a w a t))

theorem wordMoment_sum {N : ℕ} (u : RawInput 1) (M : Fin N → ℝ → ℝ)
    (hM : ∀ i a b, IntervalIntegrable (M i) volume a b) (a : ℝ) (w : List (Fin 3)) :
    wordMoment u (fun s => ∑ i, M i s) a w = fun t => ∑ i, wordMoment u (M i) a w t := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    funext t
    simp only [wordMoment,ih,Finset.mul_sum]
    exact intervalIntegral.integral_finset_sum (fun i _ => with_letter_integrable u j (wordMoment_integrable u (hM i) a w a t))

def branchSum {V : Type*} [AddCommMonoid V] (f : List (Fin 3) → V) : ℕ → List (Fin 3) → V
  | 0,w => f w
  | k+1,w => ∑ j : Fin 3, branchSum f k (w++[j])

/-- A genuine order-q remainder, not a bound on a discarded remainder.
Each low term uses its coefficient at cell entry. The final q-fold
integrals evaluate their remaining test at the earliest time. -/
theorem word_expansion (u : RawInput 1) (G : List (Fin 3) → ℝ → ℝ) {a b : ℝ} (q : ℕ)
    (hI : ∀ w s t, IntervalIntegrable (G w) volume s t)
    (hrec : ∀ w, w.length < q → ∀ t ∈ Icc a b,
      G w t = G w a + ∑ j : Fin 3, ∫ s in a..t, signedLetter j (u.val s)*G (w++[j]) s)
    (t : ℝ) (ht : t ∈ Icc a b) :
    G [] t = (∑ k ∈ range q, branchSum (fun w => G w a*wordMoment u (fun _ => 1) a w t) k []) +
      branchSum (fun w => wordMoment u (G w) a w t) q [] := by
  let F := fun w => wordMoment u (G w) a w t
  let low := fun w => G w a*wordMoment u (fun _ => 1) a w t
  have step (w : List (Fin 3)) (hw : w.length < q) :
      F w = low w + ∑ j : Fin 3, F (w++[j]) := by
    let H (j : Fin 3) := wordMoment u (G (w++[j])) a [j]
    have hH j s l : IntervalIntegrable (H j) volume s l := wordMoment_integrable u (hI _) a [j] s l
    have e := wordMoment_congr u (M:=G w) (N:=fun s => G w a + ∑ j, H j s) (hrec w hw) w ht
    change F w = _ at e
    rw [e]
    have hsum s l : IntervalIntegrable (fun y => ∑ j, H j y) volume s l := by
      simpa only [Finset.sum_apply] using (IntervalIntegrable.sum Finset.univ (fun j _ => hH j s l))
    rw [wordMoment_add u (fun _ => G w a) (fun s => ∑ j, H j s) (fun _ _ => intervalIntegrable_const) hsum,
      wordMoment_sum u H hH]
    simp only
    have hconst := congrFun (wordMoment_scale u (fun _ => 1) a (G w a) w) t
    rw [show wordMoment u (fun _ => G w a) a w t = low w by simpa [low] using hconst]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact (congrFun (wordMoment_append u (G (w++[j])) a w [j]) t).symm
  have expand (k : ℕ) (w : List (Fin 3)) (hw : k+w.length ≤ q) :
      F w = (∑ l ∈ range k, branchSum low l w)+branchSum F k w := by
    induction k generalizing w with
    | zero => simp [branchSum]
    | succ k ih =>
      rw [step w (by omega)]
      simp_rw [fun j => ih (w++[j]) (by simp; omega)]
      rw [Finset.sum_add_distrib,Finset.sum_comm]
      rw [Finset.sum_range_succ']
      simp only [branchSum]
      abel
  exact expand q [] (by simp)

end PredictiveMemory.Cubic
