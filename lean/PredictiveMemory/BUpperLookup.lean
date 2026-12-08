import PredictiveMemory.BUpperChord

/-! The normalized finite lookup used by the feedback recorder. The library
and all its weights at a given register vector are part of the fixed law. -/

noncomputable section
open Set Filter Metric
open scoped Topology
namespace PredictiveMemory.Cubic

section FiniteLookup

variable {N J : ℕ} (node : Fin N → State J) (root : Fin N) (δ : ℝ)

private def score (x : State J) (i : Fin N) : ℝ :=
  max (8*δ-dist x (node i)) 0

private def totalScore (x : State J) : ℝ := ∑ i, score node δ x i

private def topUp (x : State J) : ℝ := max (δ-totalScore node δ x) 0

/-- The node weights, with any shortfall assigned to a fixed node. -/
def lookup (x : State J) (i : Fin N) : ℝ :=
  (score node δ x i + if i = root then topUp node δ x else 0) /
    (totalScore node δ x + topUp node δ x)

private theorem mass_pos {δ : ℝ} (hδ : 0 < δ) (x : State J) :
    0 < totalScore node δ x + topUp node δ x := by
  dsimp only [topUp]
  linarith [le_max_left (δ-totalScore node δ x) 0]

theorem lookup_nonneg {δ : ℝ} (hδ : 0 < δ) (x : State J) (i : Fin N) :
    0 ≤ lookup node root δ x i := by
  apply div_nonneg _ (mass_pos node hδ x).le
  apply add_nonneg (le_max_right _ _)
  split_ifs
  · exact le_max_right _ _
  · rfl

theorem lookup_sum {δ : ℝ} (hδ : 0 < δ) (x : State J) :
    ∑ i, lookup node root δ x i = 1 := by
  simp only [lookup,← Finset.sum_div, Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  exact div_self (mass_pos node hδ x).ne'

/-- If a close node exists, normalization assigns positive mass only to
nodes within the support radius. This applies to partial records as well. -/
theorem lookup_support {δ : ℝ} (hδ : 0 < δ) (x : State J)
    (near : ∃ i, dist x (node i) ≤ 7*δ) (j : Fin N)
    (hpos : 0 < lookup node root δ x j) : dist x (node j) < 8*δ := by
  obtain ⟨i,hi⟩ := near
  have hm : δ ≤ totalScore node δ x := by
    apply le_trans _ (Finset.single_le_sum (fun k _ => le_max_right _ _ : ∀ k ∈ Finset.univ, 0 ≤ score node δ x k)
      (Finset.mem_univ i))
    exact (by linarith : δ ≤ 8*δ-dist x (node i)).trans (le_max_left _ _)
  have hz : topUp node δ x = 0 := max_eq_right (sub_nonpos.mpr hm)
  have hnum := (div_pos_iff_of_pos_right (mass_pos node hδ x)).mp hpos
  simp [hz, score] at hnum
  linarith

private theorem sum_regular {X : Type*} [PseudoEMetricSpace X] {ι : Type*} (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i, LocallyLipschitz (f i)) :
    LocallyLipschitz fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (LocallyLipschitz.const (α:=X) (0:ℝ))
  | @insert i s hi ih =>
    simpa [Finset.sum_insert hi] using (hf i).add ih

private theorem inv_regular {X : Type*} [PseudoEMetricSpace X] {g : X → ℝ}
    (hg : LocallyLipschitz g) (hn : ∀ x, g x ≠ 0) : LocallyLipschitz fun x => (g x)⁻¹ := by
  intro x
  obtain ⟨K,t,ht,hK⟩ := hg x
  obtain ⟨C,s,hs,hC⟩ := (contDiffAt_inv ℝ (n:=1) (hn x)).exists_lipschitzOnWith
  refine ⟨C*K,t ∩ g ⁻¹' s,inter_mem ht (hg.continuous.continuousAt hs),?_⟩
  exact hC.comp (hK.mono inter_subset_left) ((mapsTo_preimage g s).mono_left inter_subset_right)

theorem lookup_regular {δ : ℝ} (hδ : 0 < δ) : LocallyLipschitz (lookup node root δ) := by
  have hs (i) : LocallyLipschitz (fun x => score node δ x i) :=
    ((LocallyLipschitz.const _).sub (LipschitzWith.dist_left (node i)).locallyLipschitz).max_const _
  have ht : LocallyLipschitz (totalScore node δ) := sum_regular Finset.univ _ hs
  have hu : LocallyLipschitz (topUp node δ) := ((LocallyLipschitz.const _).sub ht).max_const _
  have hinv := inv_regular (ht.add hu) (fun x => (mass_pos node hδ x).ne')
  apply locallyLipschitz_fin
  intro i
  have hbonus : LocallyLipschitz (fun x => if i = root then topUp node δ x else 0) := by
    by_cases hi : i = root
    · simpa [hi] using hu
    · simpa [hi] using (LocallyLipschitz.const (α:=State J) (0:ℝ))
  simpa only [lookup,div_eq_mul_inv] using
    (show ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1 * p.2) by fun_prop).locallyLipschitz.comp
      (((hs i).add hbonus).prodMk hinv)

end FiniteLookup
end PredictiveMemory.Cubic
