import PredictiveMemory.BExperimentPhysicalLeaf

/-! A single signed finite expression uniformly approximates the genuine
score on all measurable inputs and all nonnegative observation times. Each
of the two integration errors uses at most half the requested tolerance. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped BigOperators NNReal Topology
namespace PredictiveMemory.CubicExperiment.PhaseGate
open BPhysical ScoreDesign Separated Packing

def comparisonPower (k : ℕ) (B : ℝ) := B+(2*(k+1):ℕ)+4

theorem price_eventually (k : ℕ) (B C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ S : ℕ, (S:ℝ) ≤ (N:ℝ)^(2*(k+1)) →
      (S:ℝ)*(C*N*(N:ℝ)^(-comparisonPower k B)) ≤ (N:ℝ)^(-B)/2 := by
  have tend := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [tend.eventually_ge_atTop (2*C),eventually_ge_atTop 2] with N hN n₂ S hc
  have n1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have pos := zero_lt_one.trans_le n1
  have Cn : 2*C*N ≤ (N:ℝ)^4 := (mul_le_mul_of_nonneg_right hN pos.le).trans
    ((le_of_eq (by ring : (N:ℝ)*N=(N:ℝ)^2)).trans (pow_le_pow_right₀ n1 (by norm_num)))
  have p := mul_le_mul hc Cn (mul_nonneg (mul_nonneg (by norm_num) hC) pos.le) (pow_nonneg pos.le _)
  have z := mul_le_mul_of_nonneg_right p (rpow_nonneg pos.le (-comparisonPower k B))
  have ex : (N:ℝ)^(2*(k+1))*(N:ℝ)^4*(N:ℝ)^(-comparisonPower k B)=(N:ℝ)^(-B) := by
    rw [←rpow_natCast,←rpow_natCast,←rpow_add pos,←rpow_add pos]
    congr 1; dsimp only [comparisonPower]; push_cast; ring
  rw [ex] at z
  linarith only [z]

theorem step_decay (k : ℕ) (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, wireStep k N*exp ((1+2*spaceCost k)*N) ≤ (N:ℝ)^(-A) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero A 1 zero_lt_one).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually_le_const (by norm_num : (0:ℝ)<1),eventually_ge_atTop 1] with N small n₁
  have pos : 0 < (N:ℝ) := by exact_mod_cast n₁
  rw [wireStep,← exp_add,rpow_neg pos.le,←one_div]
  apply (le_div_iff₀ (rpow_pos_of_pos pos _)).mpr
  have p : -stepCost k*N+(1+2*spaceCost k)*N ≤ -(N:ℝ) := by
    unfold stepCost
    linarith only [mul_le_mul_of_nonneg_right (le_abs_self (spaceCost k)) pos.le]
  apply (mul_le_mul_of_nonneg_right (exp_le_exp.mpr p) (rpow_nonneg pos.le _)).trans
  simpa [mul_comm] using small

theorem wireScore_approx_eventually {a c B r h : ℝ} (s : Scales a) (hc : 0 < c) (hB : 0 < B)
    (he : s.e < r) (hr : 0 < r) (hrh : r < h) (hβ : h < s.β₀) (hα : h < s.α) (hg : h < (1+s.γ)/2)
    (accuracy : ℝ) {R : ℕ} (hR : 0 < R) :
    ∀ᶠ N : ℕ in atTop, ∀ (hn : 1 < (N:ℝ)) (hs : 0 < count (2/100) (margin N) (width s N) s.k)
      (F : Table s c (comparisonPower s.k B+2) N),
      let S := count (2/100) (margin N) (width s N) s.k
      let D := designAt s (-1/100) (2/100) c accuracy R N hn hs
      ∀ (p : ℕ) (P : Fin S → ReturnRows.Table) (E : Fin S → Bool → Expansion (Fin (2*s.k+1))),
      (∀ l, ReturnBounds N r s.γ s.α (D.marker l 0) p (P l)) →
      (∀ l i x, (E l i).value x=polynomialState F D l (lane i) x) →
      (∀ l i, (E l i).mass ≤ exp (spaceCost s.k*N)) →
      ∀ (u : Input 1) (t : ℝ≥0), |wireScore D P E (wireStep s.k N) u t-D.score u t| ≤ (N:ℝ)^(-B) := by
  let k := s.k
  let A := comparisonPower k B
  let H := 16*(R:ℝ)*delayUnit
  let M := (spanMass (2*k-1))^2*delayMass*H
  let M' := (spanMass 0)^2*delayMass*H
  let C := endpointsCost k*M
  let C' := stepFactor k*M'
  have H0 : 0 ≤ H := by dsimp [H]; positivity [delayUnit_pos]
  have M0 : 0 ≤ M := by dsimp [M]; positivity [delayMass_nonneg]
  have M'0 : 0 ≤ M' := by dsimp [M']; positivity [delayMass_nonneg]
  have end0 : 0 ≤ endpointsCost k := sq_nonneg _
  have sc0 : 0 ≤ stepFactor k := by unfold stepFactor stepPoly; positivity
  have a0 : 0 < A := by dsimp [A,comparisonPower]; positivity
  filter_upwards [comparison_eventually s hc a0 he hr hrh hβ hα hg accuracy R,
    count_upper_eventually s,rate_eventually hR,step_decay k A,step_laws k,
    price_eventually k B C (mul_nonneg end0 M0),price_eventually k B C' (mul_nonneg sc0 M'0)]
    with N cmp countBd rate decay step price₁ price₂ hn hs F
  dsimp only
  intro p P E ret state weight u t
  let S := count (2/100) (margin N) (width s N) s.k
  let D := designAt s (-1/100) (2/100) c accuracy R N hn hs
  let ε := (N:ℝ)^(-A)
  let θ := wireStep k N
  have np := zero_lt_one.trans hn
  have nn : 0 < N := by exact_mod_cast np
  have ep : 0 ≤ ε := rpow_nonneg np.le _
  have kMass (z : ℝ) (hz : 0 ≤ z) : (∫ q in (0:ℝ)..z, |D.delay q|) ≤ delayMass := delay_mass nn hz
  have hMass (z : ℝ) (hz : 0 ≤ z) : (∫ q in (0:ℝ)..z, |D.smoothing q|) ≤ H*N := smoothing_mass hz accuracy rate.1 rate.2.1
  let V (f : LeafError.BoxError) := LeafError.value D.smoothing D.delay f t
  let I l := idealBoxPair D u l
  let J l := momentBoxPair D (P l) (E l) u
  let W l := wiresBoxPair D (P l) (E l) θ u
  have errors (l : Fin S) : |V (J l)-V (I l)| ≤ C*N*ε ∧ |V (W l)-V (J l)| ≤ C'*N*ε := by
    have regs := reg_pair D u l (P l) (E l) θ
    have core := integrate_envelope D (J l) (I l) t regs.2.1 regs.1 (2*k-1) (mul_nonneg end0 ep) kMass hMass
      (fun a b c d aa ab bc cd _ => point_box_bound F D u l (P l) (E l) (state l) ep
        (fun w v hw hv => cmp hn hs F u l w v p (P l) hw hv (ret l)) aa ab (aa.trans (ab.trans bc)) cd)
    let δ := stepFactor k*θ*exp ((1+2*spaceCost k)*N)
    have δ0 : 0 ≤ δ := mul_nonneg (mul_nonneg sc0 step.1.le) (exp_pos _).le
    have bound := integrate_envelope D (W l) (J l) t regs.2.2 regs.2.1 0 δ0 kMass hMass
      (fun a b c d aa ab bc cd _ => point_step_bound D (P l) (E l) u (ret l).mass (weight l)
        (fun z hz => abs_spanKernel_le (rpow_nonneg np.le _) hz) step.1 step.2.1 aa ab (aa.trans (ab.trans bc)) cd)
    refine ⟨core.trans_eq (by dsimp only [C,M]; ring),?_⟩
    have de := mul_le_mul_of_nonneg_left decay (mul_nonneg (mul_nonneg sc0 M'0) np.le)
    apply bound.trans
    dsimp only [δ,C',M',θ,ε] at *
    linarith only [de]
  have total (Y Z : Fin S → ℝ) (L : ℝ) (g : ∀ l, |Y l-Z l| ≤ L) :
      |(∑ l,Y l)-∑ l,Z l| ≤ S*L := by
    rw [←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun l _ => g l)).trans_eq (by simp))
  have one := (total (fun l => V (J l)) (fun l => V (I l)) _ (fun l => (errors l).1)).trans (price₁ S countBd)
  have two := (total (fun l => V (W l)) (fun l => V (J l)) _ (fun l => (errors l).2)).trans (price₂ S countBd)
  have idI (l : Fin S) : V (I l)=∫ x in domain k t,D.integrand u l t x := leaf_ideal_value D u l t
  change |(∑ l,V (W l))-∑ l,∫ x in domain k t,D.integrand u l t x| ≤ _
  simp_rw [← idI]
  linarith only [abs_sub_le (∑ l,V (W l)) (∑ l,V (J l)) (∑ l,V (I l)),one,two]

end PredictiveMemory.CubicExperiment.PhaseGate
