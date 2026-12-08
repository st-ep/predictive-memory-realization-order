import PredictiveMemory.Writes

/-! The bin means used in the cubic collision experiment. Writing time in
units of one bin changes the normalized position in the polynomial to t/M. -/

noncomputable section

open MeasureTheory Set Polynomial Filter
open scoped Topology

namespace PredictiveMemory.CubicExperiment
open Replay

/-- The mean on bin i of the sign of the write polynomial on [0,1]. -/
def entries {d M : ℕ} (p : WriteSphere d) (i : Fin M) : ℝ :=
  ∫ t in (i.val : ℝ)..(i.val + 1 : ℝ), write M p t

theorem entries_neg {d M : ℕ} (p : WriteSphere d) :
    entries (M := M) (-p) = -entries p := by
  funext i
  simp only [entries, write_neg, intervalIntegral.integral_neg, Pi.neg_apply]

theorem abs_entry_le {d M : ℕ} (p : WriteSphere d) (i : Fin M) :
    |entries p i| ≤ 1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (i.val : ℝ)) (b := i.val + 1) (f := write (M : ℝ) p) (C := 1)
    (fun t _ => by simpa [Real.norm_eq_abs] using abs_write_le (M : ℝ) p t)
  simpa [entries, Real.norm_eq_abs] using h

theorem continuous_entries {d M : ℕ} : Continuous (@entries d M) := by
  apply continuous_pi
  intro i
  apply continuous_iff_continuousAt.mpr
  intro p
  apply intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => (1 : ℝ))
  · exact .of_forall fun q => (measurable_write (M : ℝ) q).aestronglyMeasurable
  · exact .of_forall fun q => .of_forall fun t _ => by
      simpa [Real.norm_eq_abs] using abs_write_le (M : ℝ) q t
  · exact intervalIntegrable_const
  · have hM : (0 : ℝ) < M := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
    filter_upwards [ae_eval_ne_zero hM p] with t ht _
    have hpoly : Continuous (fun q : WriteSphere d => (writePoly q).eval (t/M)) := by
      simp_rw [eval_writePoly]
      apply continuous_finset_sum
      intro j _
      exact ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val).mul continuous_const
    rcases ht.lt_or_gt with h | h
    · apply (continuousAt_congr (g := fun _ => (-1 : ℝ)) _).mpr continuousAt_const
      exact (hpoly.continuousAt.tendsto.eventually (gt_mem_nhds h)).mono
        fun q hq => Real.sign_of_neg hq
    · apply (continuousAt_congr (g := fun _ => (1 : ℝ)) _).mpr continuousAt_const
      exact (hpoly.continuousAt.tendsto.eventually (lt_mem_nhds h)).mono
        fun q hq => Real.sign_of_pos hq

private theorem abs_mean_eq_one {M d : ℕ} (p : WriteSphere d) (i : Fin M)
    (h : ∀ t ∈ Ioo (i.val : ℝ) (i.val + 1 : ℝ), (writePoly p).eval (t / M) ≠ 0) :
    |entries p i| = 1 := by
  let f : ℝ → ℝ := fun t => (writePoly p).eval (t/M)
  let I := Ioo (i.val : ℝ) (i.val + 1 : ℝ)
  have hf : Continuous f := (writePoly p).continuous.comp (continuous_id.div_const _)
  have he : (∀ t ∈ I, 0 < f t) ∨ (∀ t ∈ I, f t < 0) := by
    by_contra! hboth
    obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := hboth
    obtain ⟨t, ht, hz⟩ := isPreconnected_Ioo.intermediate_value hx hy hf.continuousOn
      (show (0 : ℝ) ∈ Icc (f x) (f y) from ⟨hx', hy'⟩)
    exact h t ht hz
  have constant_mean {c : ℝ} (hs : ∀ t ∈ I, write M p t = c) : entries p i = c := by
    unfold entries
    calc
      _ = ∫ _ in (i.val : ℝ)..(i.val+1 : ℝ), c := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [volume.ae_ne (i.val+1 : ℝ)] with t ht hmem
        rw [uIoc_of_le (by linarith : (i.val : ℝ) ≤ i.val+1)] at hmem
        exact hs t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
      _ = c := by simp
  rcases he with hp | hn
  · rw [constant_mean (fun t ht => Real.sign_of_pos (hp t ht))]
    norm_num
  · rw [constant_mean (fun t ht => Real.sign_of_neg (hn t ht))]
    norm_num

/-- Each unsaturated bin contains a distinct interior root. Roots at the ends
of bins do not make an entry unsaturated. -/
theorem unsaturated_lt {d M : ℕ} (hd : 0 < d) (p : WriteSphere d) :
    (Finset.univ.filter (fun i : Fin M => |entries p i| ≠ 1)).card < d := by
  classical
  let bad := Finset.univ.filter (fun i : Fin M => |entries p i| ≠ 1)
  have roots_in_bins (i : ↥bad) :
      ∃ t ∈ Ioo (i.val.val : ℝ) (i.val.val+1 : ℝ), (writePoly p).eval (t/M) = 0 := by
    by_contra! h
    exact (Finset.mem_filter.mp i.property).2 (abs_mean_eq_one p i.val h)
  choose t hbin hroot using roots_in_bins
  let root (i : ↥bad) := t i / (M : ℝ)
  have inj : Function.Injective root := by
    intro i j h
    have hM : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.val.isLt).ne'
    have ht := (div_left_inj' hM).mp h
    have disjoint' (a b : ↥bad) (hlt : a.val.val < b.val.val) : t a < t b := by
      have hle : (a.val.val : ℝ) + 1 ≤ b.val.val := by exact_mod_cast hlt
      exact (hbin a).2.trans (hle.trans_lt (hbin b).1)
    apply Subtype.ext
    apply Fin.ext
    exact le_antisymm (le_of_not_gt (fun hlt => (disjoint' j i hlt).ne ht.symm))
      (le_of_not_gt (fun hlt => (disjoint' i j hlt).ne ht))
  have hsub : (Finset.univ.image root).val ⊆ (writePoly p).roots := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show x ∈ Finset.univ.image root from hx)
    exact (Polynomial.mem_roots (writePoly_ne_zero p)).mpr (hroot i)
  have hcard := Polynomial.card_le_degree_of_subset_roots hsub
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_coe] at hcard
  have hdeg : (writePoly p).natDegree ≤ d - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_monomial_le ..).trans (by omega)
  exact lt_of_le_of_lt (hcard.trans hdeg) (by omega)

/-- The cubic experiment uses dimension floor(M/4) and has at least three
quarters of its entries saturated, irrespective of the polynomial's roots. -/
theorem saturated_three_quarters {M : ℕ} (hM : 4 ≤ M) (p : WriteSphere (M / 4)) :
    3 * M ≤ 4 * (Finset.univ.filter (fun i : Fin M => |entries p i| = 1)).card := by
  classical
  have hu := unsaturated_lt (M := M) (by omega : 0 < M / 4) p
  have ht := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
    (fun i => |entries p i| = 1)
  simp only [Finset.card_univ, Fintype.card_fin] at ht
  have hbad : (Finset.univ.filter (fun i : Fin M => ¬ |entries p i| = 1)).card < M / 4 := by
    convert hu using 2
  omega

end PredictiveMemory.CubicExperiment
