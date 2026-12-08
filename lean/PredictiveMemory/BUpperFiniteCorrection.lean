import PredictiveMemory.BUpperProgramScale
import PredictiveMemory.BUpperHistoryRows

/-! Explicit finite signed physical history rows for the two cell corrections.
Time quadrature belongs to the fixed law and is uniform in the future. -/
noncomputable section
open Set MeasureTheory Finset Metric
open scoped NNReal Topology
namespace PredictiveMemory.Cubic.HistoryRow
open PredictiveMemory.Cubic

def detailedRow {N : ℕ} (A : PulseBank) (node : Fin N → History 1) (p : State N) (w : List (Fin 3)) : HistoryRow :=
  scale (wordSign w) (combine p (fun i => pulse A (physicalWord w) (node i)))

theorem detailedRow_read {N n : ℕ} (A : PulseBank) (P : Ensemble n 1) (node : Fin N → History 1)
    (p : List (Fin 3) → State N) (τ : Observation 1) (w : List (Fin 3)) :
    read (detailedRow A node (p w) w) (test P τ) = trueWordCorrection A P
      (fun i => jointReached P (node i)) p τ w := by
  have e (i : Fin N) : jointTest P (jointReached P (node i)) = fun ξ => test P ξ (node i) := funext (jointTest_reached P (node i))
  simp only [detailedRow,read_scale,read_combine,pulse_read,trueWordCorrection,atomRead,e]

theorem detailedRow_mass {N : ℕ} (A : PulseBank) (node : Fin N → History 1) (p : State N)
    (hn : ∀ i, 0 ≤ p i) (w : List (Fin 3)) : variation (detailedRow A node p w) = (∑ i,p i)*A.mass (physicalWord w) := by
  simp only [detailedRow,variation_scale,variation_combine,pulse_mass,abs_wordSign,one_mul,abs_of_nonneg (hn _),Finset.sum_mul]

def coarseRow {N K : ℕ} (A : PulseBank) (node : Fin N → History 1) (p : State N) (u : RawInput 1)
    (d : ℝ≥0) (tick : Fin K → unitInterval) (b : State K) (w : List (Fin 3)) : HistoryRow :=
  scale (wordSign w*(d:ℝ)^w.length) (combine p fun i => combine b fun k =>
    pulse A (physicalWord w) (appendBlock (node i) (cellPrefix (coarseInput u d) d (d*(tick k).val))))

theorem coarseRow_mass {N K : ℕ} (A : PulseBank) (node : Fin N → History 1) (p : State N) (u : RawInput 1)
    (d : ℝ≥0) (tick : Fin K → unitInterval) (b : State K) (w : List (Fin 3))
    (hp : ∀ i, 0 ≤ p i) (hb : ∀ k, 0 ≤ b k) (hs : ∑ k, b k ≤ 1) :
    variation (coarseRow A node p u d tick b w) ≤ (d:ℝ)^w.length*(∑ i,p i)*A.mass (physicalWord w) := by
  have hpw : 0 ≤ (d:ℝ)^w.length := pow_nonneg (NNReal.coe_nonneg d) _
  simp only [coarseRow,variation_scale,variation_combine,pulse_mass,abs_mul,abs_wordSign,one_mul,
    abs_of_nonneg hpw,abs_of_nonneg (hp _),abs_of_nonneg (hb _),←Finset.sum_mul]
  have h := mul_le_mul_of_nonneg_right hs (A.mass_nonneg (physicalWord w))
  rw [one_mul] at h
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Finset.sum_nonneg (s:=Finset.univ) fun i _ => hp i)) (pow_nonneg d.2 w.length)

theorem rowQuery_prefix {n : ℕ} (A : PulseBank) (P : Ensemble n 1) (c : History 1) (u : Input 1)
    (d : ℝ≥0) (t : ℝ) (w : List (Fin 2)) (τ : Observation 1) :
    read (pulse A w (appendBlock c (cellPrefix u d t))) (test P τ) =
      A.query w (jointTest P (cellState P (jointReached P c) u d t)) τ := by
  rw [pulse_read]
  congr 1
  funext ξ
  rw [test_append,←jointTest_reached,jointTest_prefix]

/-- The quadrature table precedes every population, chord library, joint
state, terminal test and physical duration. Each positive start mass is
charged the quadrature tolerance times duration to order q. -/
theorem finite_coarse_rows {κ : ℝ} (hκ : 0 < κ) :
    ∃ (K : ℕ) (tick : Fin K → unitInterval), ∀ (u : RawInput 1) (w : List (Fin 3)), w ≠ [] →
    ∃ b : State K, (∀ i, 0 ≤ b i) ∧ (∑ i, b i ≤ 1) ∧
      ∀ {n N : ℕ} (P : Ensemble n 1) (A : PulseBank) (node : Fin N → History 1) (p : State N),
        (∀ i, 0 ≤ p i) → ∀ (d : ℝ≥0) (τ : Observation 1),
        |coarseWordCorrection A P (fun i => jointReached P (node i)) p (coarseInput u d) d τ w -
          read (coarseRow A node p u d tick b w) (test P τ)| ≤
          (d:ℝ)^w.length*(∑ i,p i)*(A.mass (physicalWord w)*(6400*Real.sqrt n)*(d:ℝ)*κ) := by
  obtain ⟨K,tick,hgrid⟩ := coarse_time_quadrature hκ
  refine ⟨K,tick,fun u w hw => ?_⟩
  obtain ⟨b,hb,hm,hacc⟩ := hgrid u w hw
  refine ⟨b,hb,hm,fun P A node p hp d τ => ?_⟩
  let W := physicalWord w
  let F := fun i (s : ℝ) => A.query W (jointTest P (cellState P (jointReached P (node i)) (coarseInput u d) d (d*s))) τ
  have hlip i := scaled_coarse_probe A P (jointReached P (node i)) u d W τ
  have hread : read (coarseRow A node p u d tick b w) (test P τ) =
      (wordSign w*(d:ℝ)^w.length) * ∑ i, p i*atomRead b (fun k => F i (tick k).val) := by
    simp only [coarseRow,read_scale,read_combine,rowQuery_prefix,atomRead,F,W]
  have hsrc : coarseWordCorrection A P (fun i => jointReached P (node i)) p (coarseInput u d) d τ w =
      (wordSign w*(d:ℝ)^w.length)*∑ i,p i*wordMoment u (F i) 0 w 1 := by
    unfold coarseWordCorrection
    rw [coarse_word_rescale]
    change wordSign w*((d:ℝ)^w.length*wordMoment u (fun s => ∑ i,p i*F i s) 0 w 1) = _
    rw [wordMoment_sum u (fun i s => p i*F i s) (fun i s t => ((hlip i).continuous.intervalIntegrable s t).const_mul _)]
    simp only [wordMoment_scale,mul_assoc]
  have hpw : 0 ≤ (d:ℝ)^w.length := pow_nonneg (NNReal.coe_nonneg d) _
  rw [hsrc,hread,←mul_sub,abs_mul,abs_mul,abs_wordSign,one_mul,abs_of_nonneg hpw,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg d.2 _)
  rw [←Finset.sum_sub_distrib,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _
  rw [←mul_sub,abs_mul,abs_of_nonneg (hp i)]
  exact mul_le_mul_of_nonneg_left (hacc (F i) _ (hlip i)) (hp i)

end PredictiveMemory.Cubic.HistoryRow
