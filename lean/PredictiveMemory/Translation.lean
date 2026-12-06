import PredictiveMemory.Histories
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
open MeasureTheory Set Filter Polynomial
open scoped Topology NNReal
namespace PredictiveMemory.Replay

/-- A finite set of possible jumps: whenever two values differ, the closed
interval between their arguments contains a cut. -/
def HasCuts (f : ℝ → ℝ) (k : ℕ) : Prop :=
  ∃ C : Finset ℝ, C.card ≤ k ∧ ∀ x y, x ≤ y → f x ≠ f y → ∃ c ∈ C, c ∈ Icc x y

private theorem constant_cuts (a : ℝ) : HasCuts (fun _ => a) 0 :=
  ⟨∅,by simp,fun _ _ _ h => (h rfl).elim⟩

private theorem sign_crosses_zero {f : ℝ → ℝ} (hf : Continuous f) {x y : ℝ} (hxy : x ≤ y)
    (h : Real.sign (f x) ≠ Real.sign (f y)) : ∃ t ∈ Icc x y, f t = 0 := by
  rcases lt_trichotomy (f x) 0 with hx | hx | hx
  · by_cases hy : f y < 0
    · exact (h (by rw [Real.sign_of_neg hx, Real.sign_of_neg hy])).elim
    · exact intermediate_value_Icc hxy hf.continuousOn ⟨hx.le, le_of_not_gt hy⟩
  · exact ⟨x,⟨le_rfl,hxy⟩,hx⟩
  · by_cases hy : 0 < f y
    · exact (h (by rw [Real.sign_of_pos hx, Real.sign_of_pos hy])).elim
    · exact intermediate_value_Icc' hxy hf.continuousOn ⟨le_of_not_gt hy,hx.le⟩

private theorem write_cuts {d : ℕ} {H : ℝ≥0} (hH : 0 < H) (p : WriteSphere d) :
    HasCuts (write H p) (d-1) := by
  classical
  let P := writePoly p
  let C := P.roots.toFinset
  have hdeg : P.natDegree ≤ d-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_monomial_le _).trans (by omega)
  refine ⟨C.image (fun s => s*H), Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' P).trans hdeg)), ?_⟩
  intro x y hxy hne
  obtain ⟨t,ht,he⟩ := sign_crosses_zero (f := fun s => P.eval (s/H))
    (P.continuous.comp (continuous_id.div_const (H:ℝ))) hxy hne
  have hroot : t/(H:ℝ) ∈ C := by simpa [C] using (show P ≠ 0 ∧ P.eval (t / H) = 0 from ⟨writePoly_ne_zero p,he⟩)
  exact ⟨(t/H)*H, Finset.mem_image.mpr ⟨_,hroot,rfl⟩, by simpa [ne_of_gt (show (0:ℝ) < H from hH)] using ht⟩

private theorem cons_cuts (s : Segment) (ss : List Segment) {k l : ℕ}
    (hs : HasCuts s.value k) (htail : HasCuts (signal ss) l) :
    HasCuts (signal (s::ss)) (k+1+l) := by
  classical
  obtain ⟨C,hC,wC⟩ := hs
  obtain ⟨D,hD,wD⟩ := htail
  let E := D.image (fun u => u+(s.duration:ℝ))
  refine ⟨insert (s.duration:ℝ) C ∪ E, ?_, ?_⟩
  · calc (insert (s.duration:ℝ) C ∪ E).card ≤ (insert (s.duration:ℝ) C).card + E.card := Finset.card_union_le _ _
         _ ≤ (C.card+1)+D.card := Nat.add_le_add (Finset.card_insert_le _ _) Finset.card_image_le
         _ ≤ k+1+l := by omega
  intro x y hxy hne
  by_cases hy : y < s.duration
  · have hx := hxy.trans_lt hy
    obtain ⟨c,hc,hci⟩ := wC x y hxy (by simpa [signal,hx,hy] using hne)
    exact ⟨c,Finset.mem_union_left _ (Finset.mem_insert_of_mem hc),hci⟩
  · by_cases hx : x < s.duration
    · exact ⟨_,Finset.mem_union_left _ (Finset.mem_insert_self _ _),⟨hx.le,le_of_not_gt hy⟩⟩
    · obtain ⟨c,hc,hci⟩ := wD (x-s.duration) (y-s.duration) (by linarith)
        (by simpa [signal,hx,hy] using hne)
      exact ⟨_, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c,hc,rfl⟩), ⟨by linarith [hci.1], by linarith [hci.2]⟩⟩

private theorem program_cuts_aux {d : ℕ} {H : ℝ≥0} (hH : 0 < H) (side : Bool)
    (ps : List (WriteSphere d)) (tail : List Segment) {k : ℕ} (htail : HasCuts (signal tail) k) :
    HasCuts (signal (program H side ps ++ tail)) (ps.length * (2*(d-1)+3) + k) := by
  induction ps generalizing tail k with
  | nil => simpa [program] using htail
  | cons p ps ih =>
    have last := cons_cuts (writeSegment H p) tail (write_cuts hH p) htail
    have middle := cons_cuts (writeSegment H (if side then p else -p)) _
      (write_cuts hH (if side then p else -p)) last
    have first := cons_cuts (guard H) _ (constant_cuts 0) middle
    simpa [program, List.append_assoc, Nat.add_mul, Nat.mul_add, Nat.succ_mul, Nat.mul_succ,
      two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih _ first

theorem program_cuts {d : ℕ} {H : ℝ≥0} (hH : 0 < H) (side : Bool) (ps : List (WriteSphere d)) :
    HasCuts (signal (program H side ps)) (ps.length*(2*(d-1)+3)) := by
  simpa using program_cuts_aux hH side ps [] (constant_cuts 0)

/-- A shift by `s-h` crosses a given cut only on an interval of that length.
The integral is over `[0,1]` while the two shifted arguments can lie anywhere. -/
private theorem integral_shift_ordered {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ t, |f t| ≤ 1)
    {k : ℕ} (hc : HasCuts f k) {s h : ℝ} (hsh : h ≤ s) :
    (∫ t in (0:ℝ)..1, |f (t-s)-f (t-h)|) ≤ 2*(k:ℝ)*(s-h) := by
  classical
  obtain ⟨C,hn,hcuts⟩ := hc
  let X := fun c : ℝ => (Icc (c+h) (c+s)).indicator (fun _ : ℝ => (2:ℝ))
  have hX (c : ℝ) : Integrable (X c) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp [Real.volume_Icc]))
  have hX0 (c t : ℝ) : 0 ≤ X c t := by simp [X,indicator]; split_ifs <;> norm_num
  have hs0 (t : ℝ) : 0 ≤ ∑ c ∈ C, X c t := Finset.sum_nonneg fun c _ => hX0 c t
  have hu (t : ℝ) : |f (t-s)-f (t-h)| ≤ 2 := (abs_sub _ _).trans (by linarith [hb (t-s),hb (t-h)])
  have hi : IntervalIntegrable (fun t => |f (t-s)-f (t-h)|) volume 0 1 := by
    apply (intervalIntegrable_const (c:=(2:ℝ))).mono_fun'
    · exact (continuous_abs.measurable.comp ((hf.comp (measurable_id.sub measurable_const)).sub
        (hf.comp (measurable_id.sub measurable_const)))).aestronglyMeasurable
    · exact .of_forall fun t => by simpa [Real.norm_eq_abs] using hu t
  have hsum := integrable_finset_sum C (fun c _ => hX c)
  have hdom (t : ℝ) : |f (t-s)-f (t-h)| ≤ ∑ c ∈ C, X c t := by
    by_cases he : f (t-s) = f (t-h)
    · simpa [he] using hs0 t
    · obtain ⟨c,hc,hci⟩ := hcuts (t-s) (t-h) (by linarith) he
      have hc' : t ∈ Icc (c+h) (c+s) := ⟨by linarith [hci.2], by linarith [hci.1]⟩
      have hsumc := Finset.single_le_sum (s:=C) (f:=fun c => X c t) (fun c _ => hX0 c t) hc
      exact (hu t).trans (by simpa [X,hc'] using hsumc)
  have hInt (c : ℝ) : (∫ t, X c t) = (s-h)*2 := by
    rw [show X c = (Icc (c+h) (c+s)).indicator (fun _ => (2:ℝ)) from rfl,
      integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring
  calc (∫ t in (0:ℝ)..1, |f (t-s)-f (t-h)|) ≤ ∫ t in (0:ℝ)..1, ∑ c ∈ C, X c t :=
         intervalIntegral.integral_mono_on zero_le_one hi hsum.intervalIntegrable (fun t _ => hdom t)
       _ ≤ ∫ t, ∑ c ∈ C, X c t := by
         rw [intervalIntegral.integral_of_le zero_le_one]
         exact setIntegral_le_integral hsum (.of_forall hs0)
       _ = C.card*((s-h)*2) := by rw [integral_finset_sum _ (fun c _ => hX c)]; simp [hInt]
       _ ≤ 2*(k:ℝ)*(s-h) := by nlinarith [mul_le_mul_of_nonneg_right (show (C.card:ℝ) ≤ k by exact_mod_cast hn) (sub_nonneg.mpr hsh)]

/-- Section 3's explicit uniform translation bound for the genuine scalar waveforms. -/
theorem program_translation {d : ℕ} (hd : 0 < d) {H : ℝ≥0} (hH : 0 < H)
    (side : Bool) (ps : List (WriteSphere d)) (s : ℝ) :
    let u := signal (program H side ps)
    (∫ t in (0:ℝ)..1, |u (t-s)-u (t-H)|) ≤ 8*(ps.length:ℝ)*d*|s-H| := by
  let u := signal (program H side ps)
  have hcoef : ps.length*(2*(d-1)+3) ≤ ps.length*(4*d) := Nat.mul_le_mul_left _ (by omega)
  have hR : 2*((ps.length*(2*(d-1)+3):ℕ):ℝ) ≤ 8*(ps.length:ℝ)*d := by
    have h := (show ((ps.length*(2*(d-1)+3):ℕ):ℝ) ≤ (ps.length:ℝ)*(4*d) by exact_mod_cast hcoef)
    linarith
  have hm := measurable_signal (program H side ps); have hb := bounded_signal (program H side ps)
  have hc := program_cuts hH side ps
  change (∫ t in (0:ℝ)..1, |u (t-s)-u (t-H)|) ≤ _
  rcases le_total (H:ℝ) s with hs | hs
  · rw [abs_of_nonneg (sub_nonneg.mpr hs)]
    exact (integral_shift_ordered hm hb hc hs).trans (mul_le_mul_of_nonneg_right hR (sub_nonneg.mpr hs))
  · rw [abs_of_nonpos (sub_nonpos.mpr hs), neg_sub]
    simpa only [abs_sub_comm] using (integral_shift_ordered hm hb hc hs).trans
      (mul_le_mul_of_nonneg_right hR (sub_nonneg.mpr hs))

end PredictiveMemory.Replay
