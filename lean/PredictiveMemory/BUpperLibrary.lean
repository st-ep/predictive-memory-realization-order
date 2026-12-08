import PredictiveMemory.BUpperLookup

/-! Finite samples of actual future observations and the locally Lipschitz
chord weights. No bound on the size of either fixed library is required. -/

noncomputable section
open Set Metric
open scoped NNReal
namespace PredictiveMemory.Cubic

theorem finite_samples {X V : Type*} [Nonempty X] [MetricSpace V] [ProperSpace V]
    (f : X → V) (c : V) {R d : ℝ} (hf : ∀ x, dist (f x) c ≤ R) (hd : 0 < d) :
    ∃ (N : ℕ) (_ : 0 < N) (x : Fin N → X), ∀ y, ∃ i, dist (f y) (f (x i)) < d := by
  classical
  have hb : range f ⊆ closedBall c R := by rintro _ ⟨x,rfl⟩; exact hf x
  obtain ⟨A,hA,hfin,hn⟩ := finite_approx_of_totallyBounded
    ((isCompact_closedBall c R).totallyBounded.subset hb) d hd
  have near (y : X) : ∃ z ∈ A, dist (f y) z < d := by simpa using hn (mem_range_self y)
  obtain ⟨z,hz,_⟩ := near (Classical.arbitrary X)
  letI : Nonempty A := ⟨⟨z,hz⟩⟩
  letI := hfin.fintype
  choose x hx using fun i : A => hA i.2
  let ix := Fintype.equivFin A
  refine ⟨_,Fintype.card_pos,fun i => x (ix.symm i),fun y => ?_⟩
  obtain ⟨z,hz,h⟩ := near y
  let i : A := ⟨z,hz⟩
  refine ⟨ix i,?_⟩
  simpa only [Equiv.symm_apply_apply,hx] using h

abbrev History (m : ℕ) := (T : ℝ≥0) × Past m T
abbrev Observation (m : ℕ) := Input m × ℝ≥0

def test {n m : ℕ} (P : Ensemble n m) (τ : Observation m) (c : History m) : ℝ :=
  cutOutput P c.1 c.2 τ.1 τ.2

private def zeroWave (m : ℕ) : RawInput m := ⟨fun _ => ⟨0,zero_mem_cube m⟩,measurable_const⟩

theorem abs_test_le (P : Ensemble n m) (τ : Observation m) (c : History m) : |test P τ c| ≤ 20 := by
  let u := concat c.1 c.2 τ.1
  let T := c.1+τ.2
  change |∑ i, P.weight i * (P.unit i).readout ((P.unit i).trajectory 0 _ u T)| ≤ 20
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i, P.weight i * 20 := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_pos (P.weight_pos i)]
      apply mul_le_mul_of_nonneg_left _ (P.weight_pos i).le
      exact Upper.normalized_bound (P.unit i).readout_holo
        ((P.unit i).invariant u _ T (by rw [NormalizedUnit.initial]; exact zero_mem_cube n)
          ((P.unit i).solves _ _ _ _))
    _ = _ := by rw [← Finset.sum_mul,P.weight_sum,one_mul]

/-- A finite family of genuine tests, including a present output query,
approximates every other test uniformly on *all* histories. -/
theorem finite_test_net (P : Ensemble n m) {d : ℝ} (hd : 0 < d) :
    ∃ (J : ℕ) (query : Fin J → Observation m), (∃ j, (query j).2 = 0) ∧
      ∀ τ, ∃ j, ∀ c, |test P τ c-test P (query j) c| ≤ d := by
  letI : Nonempty (History m) := ⟨⟨0,pastOf 0 (zeroWave _)⟩⟩
  let present : Observation m := (inputOf (zeroWave _),0)
  letI : Nonempty (Observation m) := ⟨present⟩
  let C := 160*(Real.sqrt n+1)
  have hC : 0 < C := by dsimp [C]; positivity
  let a := d/(4*C)
  have ha : 0 < a := div_pos hd (by positivity)
  have hnear (c c' : History m) (h : dist (endpoints P c) (endpoints P c') < a) (τ : Observation m) :
      |test P τ c-test P τ c'| ≤ d/4 := by
    apply (test_difference P c c' ha.le h.le τ.1 τ.2).trans
    have he : a*(4*C) = d := div_mul_cancel₀ _ (by positivity)
    dsimp [C] at he
    linarith only [he, ha]
  have hb (c : History m) : dist (endpoints P c) 0 ≤ 1 := by
    rw [dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
      control_norm_le_one ⟨endpoints P c i,LowerPulse.reached_mem _ _⟩
  obtain ⟨K,_,sample,hs⟩ := finite_samples (endpoints P) 0 hb ha
  let f (τ : Observation m) : State K := fun k => test P τ (sample k)
  have ht (τ) : dist (f τ) 0 ≤ 20 := by
    rw [dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 20)).2 fun k => abs_test_le P _ _
  obtain ⟨J,_,queries,hq⟩ := finite_samples f 0 ht (show 0 < d/4 by positivity)
  refine ⟨J+1,Fin.cons present queries,⟨0,by simp [present]⟩,fun τ => ?_⟩
  obtain ⟨j,hj⟩ := hq τ
  refine ⟨j.succ,fun c => ?_⟩
  simp only [Fin.cons_succ]
  obtain ⟨k,hk⟩ := hs c
  have hvec : |test P τ (sample k) - test P (queries j) (sample k)| ≤ d/4 :=
    (dist_le_pi_dist (f τ) (f (queries j)) k).trans hj.le
  have hright := hnear c (sample k) hk (queries j)
  rw [abs_sub_comm] at hright
  have h₁ := abs_sub_le (test P τ c) (test P τ (sample k)) (test P (queries j) c)
  have h₂ := abs_sub_le (test P τ (sample k)) (test P (queries j) (sample k)) (test P (queries j) c)
  linarith only [h₁,h₂,hvec,hright,hnear c (sample k) hk τ,hd]

/-- All node and test vectors are fixed once. Evaluating `weights` requires
only the current estimates of these tests. -/
structure ChordLibrary {n m : ℕ} (P : Ensemble n m) (δ : ℝ)
    {T : ℝ≥0} (a b : Past m T) where
  N : ℕ
  J : ℕ
  parameter : Fin N → unitInterval
  query : Fin J → Observation m
  present : ∃ j, (query j).2 = 0
  net : ∀ τ, ∃ j, ∀ c, |test P τ c - test P (query j) c| ≤ δ/8
  weights : State J → State N
  regular : LocallyLipschitz weights
  nonneg : ∀ v i, 0 ≤ weights v i
  probability : ∀ v, ∑ i, weights v i = 1
  support : ∀ (c : History m) (v : State J), (∀ j, |v j-test P (query j) c| ≤ δ) →
    ∀ i, 0 < weights v i → ∀ τ, |test P τ ⟨T,chordPast a b (parameter i)⟩ - test P τ c| ≤ 10*δ

/-- The two finite nets of Appendix G and the support guarantee for every
measurable continuation, even when the estimated test vector falls off the
set of actually reached test vectors. -/
theorem chord_library {n m : ℕ} {P : Ensemble n m} {δ : ℝ} (hδ : 0 < δ)
    {T : ℝ≥0} (a b : Past m T)
    (cover : ∀ c : History m, ∃ p : unitInterval, ∀ τ,
      |test P τ c - test P τ ⟨T,chordPast a b p⟩| ≤ 3*δ) :
    Nonempty (ChordLibrary P δ a b) := by
  obtain ⟨J,query,hpresent,hnet⟩ := finite_test_net P (show 0 < δ/8 by positivity)
  let c (p : unitInterval) : History m := ⟨T,chordPast a b p⟩
  let f (p : unitInterval) : State J := fun j => test P (query j) (c p)
  have hb p : dist (f p) 0 ≤ 20 := by
    rw [dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤20)).2 fun j => abs_test_le P _ _
  obtain ⟨N,hN,parameter,hnode⟩ := finite_samples f 0 hb (show 0 < δ/4 by positivity)
  let node (i : Fin N) := f (parameter i)
  let root : Fin N := ⟨0,hN⟩
  refine ⟨⟨N,J,parameter,query,hpresent,hnet,lookup node root δ,lookup_regular node root hδ,
    lookup_nonneg node root hδ,lookup_sum node root hδ,?_⟩⟩
  intro y v hv i hi τ
  obtain ⟨p,hp⟩ := cover y
  obtain ⟨k,hk⟩ := hnode p
  have hclose : dist v (f p) ≤ 4*δ := by
    apply (dist_pi_le_iff (by positivity : 0 ≤ 4*δ)).mpr
    intro j
    exact (abs_sub_le _ (test P (query j) y) _).trans (by linarith [hv j,hp (query j)])
  have hmatch : dist v (node k) ≤ 7*δ := by
    apply (dist_triangle _ (f p) _).trans
    dsimp only [node]
    linarith
  have hgood := lookup_support node root hδ v ⟨k,hmatch⟩ i hi
  obtain ⟨j,hτ⟩ := hnet τ
  have hcoord : |v j-test P (query j) (c (parameter i))| ≤ 8*δ :=
    (dist_le_pi_dist v (node i) j).trans hgood.le
  have hnear : |test P (query j) (c (parameter i))-test P (query j) y| ≤ 9*δ := by
    rw [abs_sub_comm] at hcoord
    apply (abs_sub_le _ (v j) _).trans
    linarith [hv j]
  have hright := hτ y
  rw [abs_sub_comm] at hright
  change |test P τ (c (parameter i)) - test P τ y| ≤ 10*δ
  have h₁ := abs_sub_le (test P τ (c (parameter i))) (test P (query j) (c (parameter i))) (test P τ y)
  have h₂ := abs_sub_le (test P (query j) (c (parameter i))) (test P (query j) y) (test P τ y)
  linarith only [h₁,h₂,hright,hnear,hτ (c (parameter i)),hδ]

/-- A fixed chord with a regular library, selected solely from the handoff
hypothesis. The lookup's support is measured in all future observations. -/
theorem representative_library {n m : ℕ} {P : Ensemble n m} {δ : ℝ} (hδ : 0 < δ)
    (hs : staticOrder P δ ≤ 1) :
    ∃ (T : ℝ≥0) (a b : Past m T), Nonempty (ChordLibrary P δ a b) := by
  obtain ⟨T,a,b,h⟩ := representative_chord P hδ hs
  refine ⟨T,a,b,chord_library hδ a b fun c => ?_⟩
  obtain ⟨p,hp⟩ := h c.1 c.2
  exact ⟨p,fun τ => hp τ.1 τ.2⟩

end PredictiveMemory.Cubic
