import PredictiveMemory.BPhysicalRootDetector
import PredictiveMemory.BPhysicalTestExpansion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The size of the exact localized Newton tests on arbitrary bounded spans.
Neither the number of actual returns nor any endpoint localization is assumed. -/
noncomputable section
open Set Real Finset Filter
namespace PredictiveMemory.BPhysical.RootDetector
open CubicExperiment Gevrey

def markerCap (p : ℕ) := 2*((1/bumpMass p)/(2*halfWidth))

theorem markerCap_pos (p : ℕ) : 0 < markerCap p := by
  unfold markerCap
  exact mul_pos (by norm_num) (div_pos (one_div_pos.mpr (mass_pos p)) (mul_pos (by norm_num) halfWidth_pos))

theorem moment_size (p : ℕ) (x : ℝ) (u : Input 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (j : ℕ) :
    |(build p x).moment u (density p x) (velocityGate p) a b j| ≤ markerCap p*(b-a) := by
  obtain ⟨C,_,hC⟩ := bump_bound p
  have bumpCap (z : ℝ) : |bump p z| ≤ 1 := by simpa [Real.norm_eq_abs] using hC 0 z
  have dm (z : ℝ) : |density p x z| ≤ (1/bumpMass p)/(2*halfWidth) := by
    simp only [density,abs_div,abs_of_pos (mass_pos p),abs_of_pos (mul_pos (by norm_num : (0:ℝ)<2) halfWidth_pos)]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (bumpCap _) (mass_pos p).le)
      (mul_nonneg (by norm_num) halfWidth_pos.le)
  have hval (t : ℝ) : |(build p x).value u t| ≤ 1 := by
    have h := (build p x).step_box ((ReturnGeometry.weighted u (build p x).χ rate t)/
      ((build p x).safe (ReturnGeometry.mass u (build p x).χ rate t)))
    change (build p x).value u t ∈ Set.Icc 0 1 at h
    exact abs_le.mpr ⟨(by norm_num : -(1:ℝ) ≤ 0).trans h.1,h.2⟩
  unfold ReturnGeometry.Detector.moment
  rw [←Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=markerCap p) _).trans_eq
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  intro t ht
  rw [uIoc_of_le hab] at ht
  have ⟨h₁,h₂⟩ := address_bounds u (ha.trans ht.1.le)
  have hv : |velocity u t| ≤ 1 :=
    (abs_sub _ _).trans (by linarith only [h₁,h₂])
  have hV := step_box p ((velocity u t-2*speedFloor)/(2*speedFloor))
  change velocityGate p (velocity u t) ∈ Set.Icc 0 1 at hV
  have hV' : |velocityGate p (velocity u t)| ≤ 1 := abs_le.mpr ⟨(by norm_num : -(1:ℝ) ≤ 0).trans hV.1,hV.2⟩
  simp only [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ (2*1*((1/bumpMass p)/(2*halfWidth)))*1*1 := by
      have hm := mass_pos p
      have hw := halfWidth_pos
      gcongr <;> first | positivity | exact hv | exact dm _ | exact hV' | exact pow_le_one₀ (abs_nonneg _) (hval _)
    _ = _ := by unfold markerCap; ring

theorem test_size (p : ℕ) (x T : ℝ) (u : Input 1) {a b D : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hD : b-a ≤ D) : |test p x T u a b| ≤ (capacity T+1:ℝ)*(1+markerCap p*D)^(capacity T) := by
  let E := TestExpansion.polynomial (capacity T)
  let m := (build p x).moment u (density p x) (velocityGate p) a b
  let H := 1+markerCap p*D
  have hD₀ := (sub_nonneg.mpr hab).trans hD
  have hcap := markerCap_pos p
  have hH : 1 ≤ H := by dsimp [H]; linarith only [mul_nonneg hcap.le hD₀]
  have hm (j : ℕ) : |m j| ≤ H := (moment_size p x u ha hab j).trans (by
    dsimp [H]; linarith only [mul_le_mul_of_nonneg_left hD hcap.le])
  change |returnTest (capacity T) m| ≤ _
  rw [E.exact_value m]
  apply (abs_sum_le_sum_abs ..).trans
  rw [←E.mass,sum_mul]
  apply sum_le_sum
  intro i _
  rw [abs_mul,Finset.abs_prod]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ ∏ _j : Fin (E.length i), H := prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => hm _)
    _ = H^(E.length i) := by simp
    _ ≤ H^(capacity T) := pow_le_pow_right₀ hH (E.length_le i)

/-- On spans of length at most N², the raw test product, including a unit
of slack for the sampling error, costs less than exp(N^r) for every r>γ. -/
theorem pair_size_eventually (p : ℕ) {γ r : ℝ} (hγ : 0 < γ) (hr : γ < r) :
    ∀ᶠ N : ℕ in atTop, ∀ (x : ℝ) (u : Input 1) (l h : Bool → ℝ),
      (∀ i, 0 ≤ l i) → (∀ i, l i ≤ h i) → (∀ i, h i-l i ≤ (N:ℝ)^2) →
      |test p x ((N:ℝ)^γ) u (l false) (h false)*test p x ((N:ℝ)^γ) u (l true) (h true)|+1 ≤
        exp ((N:ℝ)^r) := by
  let A := 1/(speedFloor/4)+3
  have hs : 0 < speedFloor/4 := by norm_num [speedFloor]
  have hA : 0 < A := by dsimp [A]; positivity
  have hcoef : 0 < 1/(10*A) := by positivity
  have small := (isLittleO_log_rpow_rpow_atTop 1 (sub_pos.mpr hr)).bound hcoef
  have nat := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [nat.eventually small,nat.eventually_ge_atTop (1+markerCap p),
    nat.eventually_ge_atTop (exp 1),eventually_ge_atTop 2] with N hg hcap hlog hn x u l h hl hh hd
  have n1 : 1 ≤ (N:ℝ) := by exact_mod_cast hn.trans' (by decide : 1 ≤ 2)
  have np := zero_lt_one.trans_le n1
  have lg : 1 ≤ log N := (le_log_iff_exp_le np).mpr hlog
  rw [rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ log N),
    abs_of_nonneg (rpow_nonneg np.le _)] at hg
  have ng : 1 ≤ (N:ℝ)^γ := one_le_rpow n1 hγ.le
  let K := capacity ((N:ℝ)^γ)
  have floor := Nat.floor_le (div_nonneg (rpow_nonneg np.le γ) hs.le)
  have hk : (K:ℝ)+1 ≤ A*(N:ℝ)^γ := by
    dsimp [K,capacity,A]; push_cast; rw [add_mul,one_div,←div_eq_inv_mul]; linarith only [floor,ng]
  have base : 1+markerCap p*(N:ℝ)^2 ≤ (N:ℝ)^3 := by
    calc
      _ ≤ (1+markerCap p)*(N:ℝ)^2 := by linarith [one_le_pow₀ n1 (n:=2)]
      _ ≤ (N:ℝ)*(N:ℝ)^2 := mul_le_mul_of_nonneg_right hcap (sq_nonneg _)
      _ = _ := by ring
  let bound := exp (4*(A*(N:ℝ)^γ)*log N)
  have each (i : Bool) : |test p x ((N:ℝ)^γ) u (l i) (h i)| ≤ bound := by
    apply (test_size p x ((N:ℝ)^γ) u (hl i) (hh i) (hd i)).trans
    change ((K:ℝ)+1)*(1+markerCap p*(N:ℝ)^2)^K ≤ _
    calc
      _ ≤ exp ((K:ℝ)+1) * ((N:ℝ)^3)^K := by
        apply mul_le_mul ((by linarith [Real.add_one_le_exp ((K:ℝ)+1)] : (K:ℝ)+1 ≤ _))
          (pow_le_pow_left₀ (by positivity [markerCap_pos p]) base K) (by positivity [markerCap_pos p]) (exp_pos _).le
      _ = exp (((K:ℝ)+1)+3*K*log N) := by
        rw [show (N:ℝ)^3=exp (3*log N) by rw [show (3:ℝ)=↑(3:ℕ) by norm_num,exp_nat_mul,exp_log np],
          ←exp_nat_mul,←exp_add]; congr 1; ring
      _ ≤ bound := by
        apply exp_le_exp.mpr
        have h₁ := le_mul_of_one_le_right (show 0 ≤ A*(N:ℝ)^γ by positivity) lg
        have h₂ := mul_le_mul_of_nonneg_right (show (K:ℝ) ≤ A*(N:ℝ)^γ by linarith only [hk]) (zero_le_one.trans lg)
        linarith only [hk,h₁,h₂]
  have hmul := mul_le_mul (each false) (each true) (abs_nonneg _) (exp_pos _).le
  have hb : 1 ≤ bound*bound := by dsimp [bound]; rw [←exp_add]; exact one_le_exp (by positivity)
  rw [abs_mul]
  calc
    _ ≤ 2*(bound*bound) := by linarith only [hmul,hb]
    _ ≤ exp 1*(bound*bound) := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (by positivity : 0 ≤ bound*bound)
    _ = exp (1+8*A*(N:ℝ)^γ*log N) := by dsimp [bound]; rw [←exp_add,←exp_add]; congr 1; ring
    _ ≤ _ := by
      apply exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left hg (show 0 ≤ (10*A)*(N:ℝ)^γ by positivity)
      have id : (10*A*(N:ℝ)^γ)*(1/(10*A)*(N:ℝ)^(r-γ)) = (N:ℝ)^r := by
        rw [show (10*A*(N:ℝ)^γ)*(1/(10*A)*(N:ℝ)^(r-γ))=(N:ℝ)^γ*(N:ℝ)^(r-γ) by field_simp,
          ←rpow_add np]; congr 1; ring
      rw [id] at hmul
      have hbase : 1 ≤ A*(N:ℝ)^γ := by linarith only [hk,Nat.cast_nonneg K (α:=ℝ)]
      have hbase' := le_mul_of_one_le_right (show 0 ≤ A*(N:ℝ)^γ by positivity) lg
      linarith only [hmul,hbase,hbase']

end PredictiveMemory.BPhysical.RootDetector
