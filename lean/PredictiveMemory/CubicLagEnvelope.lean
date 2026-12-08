import PredictiveMemory.CubicScoreRate

/-! Uniform integrability of a long-lag contribution. All free event
times lie between the first write marker and the last read. Half of the
exponential decay may therefore be distributed among all free variables. -/
noncomputable section
open MeasureTheory Set Real
open scoped BigOperators
namespace PredictiveMemory.CubicExperiment.ScoreDesign
variable {k S : ℕ}

theorem join_write (x : RateTimes k) (t : ℝ) : (joinTimes k (x,t)).1 = x.1 := rfl

theorem join_read_internal (x : RateTimes k) (t : ℝ) (i : Fin (2*k)) :
    (joinTimes k (x,t)).2 i.castSucc = x.2 i := by
  change ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (2*k+1) => ℝ) (Fin.last (2*k))).symm
    (t,x.2)) i.castSucc = _
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]

def timeBox (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) := Icc 0 (fun _ => t)
def freeBox (k : ℕ) (t : ℝ) : Set (RateTimes k) := timeBox (2*k+1) t ×ˢ timeBox (2*k) t
def laplaceWeight (n : ℕ) (c t : ℝ) (x : Fin n → ℝ) := ∏ i, exp (-c*(t-x i))
def freeWeight (k : ℕ) (c t : ℝ) (x : RateTimes k) :=
  laplaceWeight (2*k+1) c t x.1 * laplaceWeight (2*k) c t x.2

theorem laplace_box {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (n : ℕ) :
    (∫ x in timeBox n t, laplaceWeight n c t x) ≤ (1/c)^n := by
  have h : |Bilinear.response c 0 (fun _ => 1) t| ≤ 1/c := Bilinear.response_bound ht
    (by rw [abs_zero]; positivity) intervalIntegrable_const (by intro s _; rw [abs_one,mul_one_div_cancel hc.ne'])
  rw [Bilinear.response_duhamel] at h
  simp only [mul_zero,zero_add,mul_one] at h
  have hsingle : (∫ x in Icc (0:ℝ) t, exp (-c*(t-x))) ≤ 1/c := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht]
    exact (le_abs_self _).trans h
  change (∫ x, laplaceWeight n c t x ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict (Icc 0 _)) ≤ _
  rw [← pi_univ_Icc,Measure.restrict_pi_pi]
  unfold laplaceWeight
  rw [integral_fin_nat_prod_eq_prod (E := fun _ : Fin n => ℝ) (fun (_ : Fin n) (a : ℝ) => exp (-c*(t-a)))]
  simp only [Pi.zero_apply,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact
    pow_le_pow_left₀ (setIntegral_nonneg measurableSet_Icc (fun x _ => (exp_pos _).le)) hsingle n

theorem freeWeight_mass {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    (∫ x in freeBox k t, freeWeight k c t x) ≤ (1/c)^(4*k+1) := by
  change (∫ x in (timeBox (2*k+1) t) ×ˢ (timeBox (2*k) t), laplaceWeight _ c t x.1 * laplaceWeight _ c t x.2 ∂(volume : Measure (Fin (2*k+1) → ℝ)).prod (volume : Measure (Fin (2*k) → ℝ))) ≤ _
  rw [setIntegral_prod_mul (laplaceWeight (2*k+1) c t) (laplaceWeight (2*k) c t)]
  apply (mul_le_mul (laplace_box hc ht (2*k+1)) (laplace_box hc ht (2*k))
    (setIntegral_nonneg measurableSet_Icc (fun x _ => Finset.prod_nonneg fun i _ => (exp_pos _).le))
    (by positivity)).trans_eq
  rw [← pow_add]
  congr 1; omega

theorem free_between (x : RateTimes k) (t : ℝ) (hx : joinTimes k (x,t) ∈ pairEvents k) :
    let R := atLabel x.1 0
    0 ≤ R ∧ (∀ i, R ≤ x.1 i ∧ x.1 i ≤ t) ∧ (∀ i, R ≤ x.2 i ∧ x.2 i ≤ t) := by
  obtain ⟨⟨hR,h₁⟩,⟨_,h₂⟩,hz⟩ := hx
  have hlast := terminal_joinTimes (x,t)
  have hr := (h₂ 0).1.trans (h₂ 0).2
  simp only [join_write] at h₁ hR hz
  dsimp only at hlast
  rw [hlast] at hr
  have he := (h₁ 0).1.trans (h₁ 0).2
  refine ⟨hR,fun i => ⟨(h₁ i).1,(h₁ i).2.trans (hz.trans hr)⟩,fun i => ?_⟩
  have h := h₂ i.castSucc
  rw [join_read_internal,hlast] at h
  exact ⟨he.trans (hz.trans h.1),h.2⟩

theorem free_supported (x : RateTimes k) (t : ℝ) (hx : joinTimes k (x,t) ∈ pairEvents k) :
    x ∈ freeBox k t := by
  obtain ⟨h,h₁,h₂⟩ := free_between x t hx
  exact ⟨⟨fun i => h.trans (h₁ i).1,fun i => (h₁ i).2⟩,
    ⟨fun i => h.trans (h₂ i).1,fun i => (h₂ i).2⟩⟩

def freeDecay (k : ℕ) : ℝ := 1/(2*((4*k+1:ℕ):ℝ))

theorem exponential_lag_split {t L R : ℝ} {x : RateTimes k} (hgap : L ≤ t-R)
    (hw : ∀ i, R ≤ x.1 i) (hr : ∀ i, R ≤ x.2 i) :
    exp (-(t-R)) ≤ exp (-L/2) * freeWeight k (freeDecay k) t x := by
  have cpos : 0 < freeDecay k := by unfold freeDecay; positivity
  have one {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, R ≤ a i) :
      (n:ℝ)*(-freeDecay k*(t-R)) ≤ ∑ i, -freeDecay k*(t-a i) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
        mul_le_mul_of_nonpos_left (sub_le_sub_left (ha i) t) (neg_nonpos.mpr cpos.le))
  have h₁ := one x.1 hw
  have h₂ := one x.2 hr
  have id : ((2*k+1:ℕ):ℝ)*(-freeDecay k*(t-R))+((2*k:ℕ):ℝ)*(-freeDecay k*(t-R))=-(t-R)/2 := by
    unfold freeDecay; push_cast; field_simp; ring
  have h := add_le_add h₁ h₂
  rw [id] at h
  simp only [freeWeight,laplaceWeight,← Real.exp_sum,← exp_add,exp_le_exp]
  linarith

end PredictiveMemory.CubicExperiment.ScoreDesign
