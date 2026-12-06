import PredictiveMemory.LowerFamilySphere
import PredictiveMemory.LowerPulseChoice

noncomputable section
open Set Metric MeasureTheory Real
open scoped NNReal
namespace PredictiveMemory.LowerFamily
open LowerPulse

/-- A real extension of the terminal output on the near-origin cube.
The derivative in the physical first-coordinate direction is the probe. -/
structure ReadSample {n k : ℕ} (hk : 0<k) (η : ℝ) (v : Input 1) (t : ℝ≥0)
    (probe : Units n k → State (n+1) → ℝ) where
  value : Units n k → State (n+1) → ℝ
  physical : ∀ ξ (x : Control (n+1)), ‖x.val‖≤η → value ξ x.val = observe (unit hk ξ) v t x
  smooth : ∀ ξ x, ‖x‖≤η → DifferentiableAt ℝ (value ξ) x
  first : ∀ ξ x, ‖x‖≤η → fderiv ℝ (value ξ) x (Pi.single 0 1) = probe ξ x
  continuous_probe : ∀ ξ, ContinuousOn (probe ξ) (closedBall 0 η)

private theorem segment_linear {n : ℕ} (x y : State n) (θ : ℝ) :
    segmentState x y θ = x + θ • (y-x) := by
  ext j; simp [segmentState]; ring

private theorem segment_norm {n : ℕ} {x y : State n} {η θ : ℝ}
    (hx : ‖x‖≤η) (hy : ‖y‖≤η) (hθ : θ∈Icc (0:ℝ) 1) : ‖segmentState x y θ‖≤η := by
  have he : segmentState x y θ = (1-θ) • x + θ • y := by ext j; rfl
  rw [he]; apply (norm_add_le ..).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hθ.1,abs_of_nonneg (sub_nonneg.mpr hθ.2)]
  nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hθ.2),mul_le_mul_of_nonneg_left hy hθ.1]

theorem ReadSample.difference {n k : ℕ} {hk : 0<k} {η : ℝ} {v : Input 1} {t : ℝ≥0}
    {probe : Units n k → State (n+1) → ℝ} (S : ReadSample hk η v t probe)
    (ξ : Units n k) {x y : Control (n+1)} (hx : ‖x.val‖≤η) (hy : ‖y.val‖≤η) {a : ℝ}
    (he : ∀ i, y.val i-x.val i = if i=0 then a else 0) :
    let f := fun θ => probe ξ (segmentState x.val y.val θ)
    IntervalIntegrable f volume 0 1 ∧
      observe (unit hk ξ) v t y - observe (unit hk ξ) v t x = a*∫ θ in (0:ℝ)..1, f θ := by
  let g := fun θ => segmentState x.val y.val θ
  have hg : Continuous g := by simp only [g,segment_linear]; fun_prop
  have hmaps : MapsTo g (Icc (0:ℝ) 1) (closedBall 0 η) :=
    fun θ hθ => mem_closedBall_zero_iff.mpr (segment_norm hx hy hθ)
  have hi : IntervalIntegrable (fun θ => probe ξ (g θ)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (S.continuous_probe ξ).comp hg.continuousOn hmaps
  refine ⟨hi,?_⟩
  have hY : y.val-x.val = a • (Pi.single 0 1 : State (n+1)) := by
    ext i; rw [Pi.sub_apply,he]; by_cases h : i=0 <;> simp [h]
  have hd (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1) :
      HasDerivAt (fun s => S.value ξ (g s)) (a*probe ξ (g θ)) θ := by
    have hh : HasDerivAt g (y.val-x.val) θ := by
      simp only [g,segment_linear]
      simpa using ((hasDerivAt_id θ).smul_const (y.val-x.val)).const_add x.val
    have hnorm := segment_norm hx hy hθ
    have hv := (S.smooth ξ (g θ) hnorm).hasFDerivAt.comp_hasDerivAt θ hh
    rw [hY,map_smul,S.first ξ _ hnorm] at hv
    exact hv
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (zero_le_one : (0:ℝ)≤1)
    (fun θ hθ => (hd θ hθ).continuousAt.continuousWithinAt)
    (fun θ hθ => hd θ (Ioo_subset_Icc_self hθ)) (hi.const_mul a)
  have g0 : g 0 = x.val := by ext i; simp [g,segmentState]
  have g1 : g 1 = y.val := by ext i; simp [g,segmentState]
  simp only [g0,g1,S.physical ξ y hy,S.physical ξ x hx,intervalIntegral.integral_const_mul] at heq
  exact heq.symm

/-- Each Walsh character may use a different finite list of programs.
After the antipodal direction is given, one program from one list suffices. -/
theorem separation_of_read_samples {n k : ℕ} (hk : 0<k) (η κ e B : ℝ)
    (he : 0≤e) (hκ : 0≤κ) (hgain : e*sqrt (N n k)+B*κ<1)
    (input : SignedProgram → Input 1) (probe : SignedProgram → Units n k → State (n+1) → ℝ)
    (tests : ∀ S : Finset (Index n k), ∃ L : List (ℝ × SignedProgram),
      (∑ j : Fin L.length, |L[j].1|) ≤ B ∧
      (∀ j : Fin L.length, Nonempty (ReadSample hk η (input L[j].2) (programDuration L[j].2) (probe L[j].2))) ∧
      ∀ ξ x, ‖x‖≤η →
        |character S ξ - ∑ j : Fin L.length, L[j].1 * probe L[j].2 ξ x| ≤ e) :
    SegmentSeparation n k hk η κ := by
  intro T neg pos p R hR hnear hdiff
  let α (ξ : Units n k) := p.val ((Fintype.equivFin _) ξ)
  have hα : ∑ ξ, (α ξ)^2=1 := by
    rw [Fintype.sum_equiv (Fintype.equivFin _) (fun ξ => (α ξ)^2) (fun i => (p.val i)^2) (fun _ => rfl)]
    have h := EuclideanSpace.norm_sq_eq p.val
    simpa only [mem_sphere_zero_iff_norm.mp p.property,one_pow,Real.norm_eq_abs,sq_abs] using h.symm
  obtain ⟨S,hS⟩ := exists_walsh_ge_one α hα
  obtain ⟨L,hbudget,hl,happrox⟩ := tests S
  let x (ξ : Units n k) : Control (n+1) := ⟨reached (unit hk ξ) neg,reached_mem _ _⟩
  let y (ξ : Units n k) : Control (n+1) := ⟨reached (unit hk ξ) pos,reached_mem _ _⟩
  let f (j : Fin L.length) (ξ : Units n k) := fun θ => probe L[j].2 ξ (segmentState (x ξ).val (y ξ).val θ)
  have hcalc (j : Fin L.length) (ξ : Units n k) := (hl j).some.difference ξ (x:=x ξ) (y:=y ξ)
    (hnear ξ).1 (hnear ξ).2 (hdiff ξ)
  obtain ⟨j,hj⟩ := one_forward_probe_for_character α hα f (fun j ξ => (hcalc j ξ).1)
    he hκ hgain S hS (fun j => L[j].1) hbudget (fun ξ θ hθ => happrox _ _ (segment_norm (hnear ξ).1 (hnear ξ).2 hθ))
  refine ⟨input L[j].2,programDuration L[j].2,?_⟩
  have heq : ∑ ξ, (observe (unit hk ξ) (input L[j].2) (programDuration L[j].2) (y ξ) -
      observe (unit hk ξ) (input L[j].2) (programDuration L[j].2) (x ξ)) =
      (2*R)*∑ ξ, α ξ * ∫ θ in (0:ℝ)..1, f j ξ θ := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ξ _
    rw [(hcalc j ξ).2]; dsimp only [α,f,x,y]; ring
  rw [heq,abs_mul,abs_of_nonneg (by positivity : 0≤2*R)]
  exact mul_le_mul_of_nonneg_left hj (by positivity)
end PredictiveMemory.LowerFamily
