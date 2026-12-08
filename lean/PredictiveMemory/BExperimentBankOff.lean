import PredictiveMemory.BExperimentBankPartition

/-! Quartic cost of every off-diagonal region in the observable score.
Across-bank pairs cost O(H^-4); within-bank offsets have a uniformly
summable quartic row. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped BigOperators NNReal ENNReal
namespace PredictiveMemory.CubicExperiment.Calendar.Schedule
open ScoreDesign
variable {k S J R : ℕ} {D : ScoreDesign k S}

def price (P H : ℝ) (p q : Fin R × Fin J) :=
  (if p.1=q.1 then offsetCost P p.2 q.2 else 0)+1/H^4

theorem offset_nonneg {J : ℕ} {P : ℝ} (i j : Fin J) : 0 ≤ offsetCost P i j := by
  unfold offsetCost
  split_ifs <;> positivity

theorem price_nonneg (P H : ℝ) (p q : Fin R × Fin J) : 0 ≤ price P H p q := by
  unfold price; split_ifs <;> positivity [offset_nonneg p.2 q.2 (P:=P)]

theorem total_price {P H : ℝ} (hP : 0 < P) :
    (∑ z : (Fin R × Fin J) × (Fin R × Fin J), price P H z.1 z.2) ≤
      (R*J:ℕ)*(64/P^4)+((R*J:ℕ):ℝ)^2/H^4 := by
  classical
  unfold price
  rw [Finset.sum_add_distrib]
  have row (p : Fin R × Fin J) :
      ∑ q : Fin R × Fin J, (if p.1=q.1 then offsetCost P p.2 q.2 else 0) ≤ 64/P^4 := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single p.1 (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
    simp only [if_pos rfl]
    exact offset_sum hP p.2
  have hsame : (∑ z : (Fin R × Fin J) × (Fin R × Fin J), (if z.1.1=z.2.1 then offsetCost P z.1.2 z.2.2 else 0)) ≤ ((R*J:ℕ):ℝ)*(64/P^4) := by
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_le_sum (s:=Finset.univ) (fun p _ => row p)).trans_eq (by simp)
  have cross : (∑ _z : (Fin R × Fin J) × (Fin R × Fin J), (1/H^4)) = ((R*J:ℕ):ℝ)^2/H^4 := by
    simp [sq]
    ring
  rw [cross]
  exact add_le_add hsame le_rfl

structure OffBudget (D : ScoreDesign k S) (H M : ℝ) : Prop where
  nonneg : 0 ≤ M
  delay : ∀ z, 0 ≤ z → |D.delay z| ≤ (1281:ℝ)^4/(1+|z-H|)^4
  arms : ∀ (u : Input 1) (l : Fin S) (read : Bool) (b : ℝ), (∫⁻ x in terminalStrip k (b-windowLength) b,
    D.armDensity u l (lane read) x) ≤ ENNReal.ofReal M

theorem off_mass (g : Schedule D J) (hP : 8 ≤ (g.P:ℝ)) (hH : 0 < (g.H:ℝ)) (u : Input 1) (l : Fin S) (t : ℝ≥0)
    {M : ℝ} (hm : OffBudget D g.H M) (hZ : ∀ z, 0 ≤ z → |D.smoothing z| ≤ 1)
    (p q : Fin R × Fin J) :
    (∫ x in (g.offRegion p q) ∩ domain k t, |D.integrand u l t x|) ≤
      ((1281:ℝ)^4*(4000*M)^2)*price g.P g.H p q := by
  classical
  by_cases he : p=q
  · subst q
    simp only [offRegion,if_true,empty_inter,setIntegral_empty]
    exact mul_nonneg (by positivity) (price_nonneg ..)
  let A := g.region p.1 p.2 q.1 q.2 ∩ domain k t
  have Aₘ : MeasurableSet A := (g.region_meas ..).inter (domain_closed k t).measurableSet
  have coef : 0 ≤ (1281:ℝ)^4*price g.P g.H p q := mul_nonneg (by norm_num) (price_nonneg ..)
  have h := D.physical_pair_mass u l t A Aₘ inter_subset_right coef zero_le_one hm.nonneg
    (inter_subset_left.trans (g.region_terminal_strips ..)) (fun x hx => by
      let wr := atLabel x.1 (2*k); let rr := atLabel x.2 0
      have hb := (within_iff ..).mp hx.1.1
      have hr := (within_iff ..).mp hx.1.2
      have wtime : wr-slotTime J g.P g.H p.1 p.2 ∈ Icc (0:ℝ) 4 := by
        simpa [wr,atLabel_last,start] using hb (Fin.last (2*k))
      have rtime : rr-(slotTime J g.P g.H q.1 q.2+g.H) ∈ Icc (0:ℝ) 4 := by
        simpa [rr,atLabel,start] using hr 0
      change |D.delay (rr-wr)| ≤ _
      apply (hm.delay _ (sub_nonneg.mpr hx.2.2.1)).trans
      rw [show (1281:ℝ)^4/(1+|rr-wr-g.H|)^4=(1281:ℝ)^4*(1/(1+|rr-wr-g.H|)^4) by ring]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      by_cases hsame : p.1=q.1
      · have hne : p.2≠q.2 := fun h => he (Prod.ext hsame h)
        rw [← hsame] at rtime
        apply (same_block_lag hP p.2 q.2 hne wtime rtime).trans
        unfold price; rw [if_pos hsame]; exact le_add_of_nonneg_right (by positivity)
      · apply (cross_block_lag g.period hH p.1 q.1 p.2 q.2 hsame wtime rtime).trans
        simp [price,hsame])
    (fun x hx => hZ _ (sub_nonneg.mpr hx.2.2.2.1)) (hm.arms u l false) (hm.arms u l true)
  rw [offRegion,if_neg he]
  exact h.trans_eq (by ring)

theorem off_total (g : Schedule D J) (hP : 8 ≤ (g.P:ℝ)) (hH : 0 < (g.H:ℝ)) (u : Input 1) (l : Fin S) (t : ℝ≥0)
    {M : ℝ} (hm : OffBudget D g.H M) (hZ : ∀ z, 0 ≤ z → |D.smoothing z| ≤ 1) :
    (∑ z : (Fin R × Fin J) × (Fin R × Fin J), ∫ x in (g.offRegion z.1 z.2) ∩ domain k t, |D.integrand u l t x|) ≤
      ((1281:ℝ)^4*(4000*M)^2)*((R*J:ℕ)*(64/(g.P:ℝ)^4)+((R*J:ℕ):ℝ)^2/(g.H:ℝ)^4) := by
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun z _ => g.off_mass hP hH u l t hm hZ z.1 z.2)).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (total_price (by linarith)) (by positivity)

end PredictiveMemory.CubicExperiment.Calendar.Schedule
