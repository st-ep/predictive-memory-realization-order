import PredictiveMemory.BUpperWordRule

/-! Telescoping signed program composition in its chronological order. -/
noncomputable section
open Set Filter Metric Finset
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

theorem PulseBank.word_error (A : PulseBank) {n : ℕ} (U : NormalizedUnit n 1) (c : Control n)
    (g : Upper.CState n → ℂ) (q : ℕ) {step radius τ : ℝ} (hs : 0 ≤ step) (hτ : 0 ≤ τ)
    (hmove : ∀ (x : Control n) l i, dist (A.next U x l i).val x.val ≤ step)
    (hlocal : ∀ (x : Control n), dist x.val c.val ≤ radius → ∀ (j : Fin 2) (v : List (Fin 2)), v.length < q →
      ‖Upper.derivAlong U j (Upper.wordOp U v g) (Upper.complexify x.val) -
        A.sample U j (fun z => Upper.wordOp U v g (Upper.complexify z.val)) x‖ ≤ τ)
    (w : List (Fin 2)) (hw : w.length ≤ q) (x : Control n) (hx : dist x.val c.val+w.length*step ≤ radius) :
    ‖Upper.wordOp U w g (Upper.complexify x.val)-A.word U g w x‖ ≤ (1+A.normBound)^w.length * τ := by
  induction w generalizing x with
  | nil => simpa [Upper.wordOp,PulseBank.word] using hτ
  | cons j w ih =>
    have hlen : w.length < q := hw
    have hx' : dist x.val c.val ≤ radius := (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hs)).trans hx
    let G := fun z : Control n => Upper.wordOp U w g (Upper.complexify z.val)
    have e := A.sample_distance U j x G (A.word U g w) (E:=(1+A.normBound)^w.length*τ) (fun l i => by
      apply ih hlen.le
      have h := dist_triangle (A.next U x l i).val x.val c.val
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hx
      linarith only [h,hmove x l i,hx])
    have h₀ : 1 ≤ 1 + A.normBound := by linarith [A.normBound_nonneg]
    have hh : τ ≤ (1+A.normBound)^w.length*τ := le_mul_of_one_le_left hτ (one_le_pow₀ h₀)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (A.sample U j G x) _).trans
    refine ((add_le_add (hlocal x hx' j w hlen) e).trans ?_)
    apply (add_le_add hh (le_refl _)).trans_eq
    simp only [List.length_cons,pow_succ]
    ring

/-- Every leaf follows a sequence of genuine inputs. Substituting any terminal
observable with the same real values throughout the ball preserves the row. -/
theorem PulseBank.word_congr (A : PulseBank) {n : ℕ} (U : NormalizedUnit n 1) (c : Control n)
    {g h : Upper.CState n → ℂ} {step radius : ℝ}
    (hmove : ∀ (x : Control n) l i, dist (A.next U x l i).val x.val ≤ step)
    (hreal : ∀ y : Control n, dist y.val c.val ≤ radius → g (Upper.complexify y.val) = h (Upper.complexify y.val))
    (w : List (Fin 2)) (x : Control n) (hx : dist x.val c.val+w.length*step ≤ radius) :
    A.word U g w x = A.word U h w x := by
  induction w generalizing x with
  | nil => exact hreal x (by simpa using hx)
  | cons j w ih =>
    unfold PulseBank.word PulseBank.sample
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply ih
    have h := dist_triangle (A.next U x l i).val x.val c.val
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hx
    linarith only [h,hmove x l i,hx]

end PredictiveMemory.Cubic
