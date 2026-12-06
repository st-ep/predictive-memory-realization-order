import PredictiveMemory.Bilinear

noncomputable section
open Set MeasureTheory Filter Real
open scoped NNReal Topology

namespace PredictiveMemory.Bilinear

/-- Extend each coordinate by its integral primitive. The extension agrees on the
entire horizon, even at the endpoints. Its derivative agrees a.e. on that horizon. -/
theorem coordinate_primitive {n m : ℕ} {F : State n → Control m → State n}
    {u : Input m} {x : ℝ → State n} {T : ℝ≥0} (hx : SolvesThrough F u x T) (i : Fin n) :
    ∃ v : ℝ → ℝ, AbsolutelyContinuousOnInterval v 0 T ∧
      (∀ s ∈ Icc (0:ℝ) T, v s = x s i) ∧
      ∀ᵐ s : ℝ, s ∈ Icc (0:ℝ) T → HasDerivAt v (F (x s) ((inputRep u).val s) i) s := by
  let f (s : ℝ) := F (x s) ((inputRep u).val s) i
  have hT := hx T ⟨T.coe_nonneg, le_rfl⟩
  have hI : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le T.coe_nonneg).mpr (hT.1.eval i)
  let v (s : ℝ) := x 0 i + ∫ b in 0..s, f b
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => x 0 i) 0 T :=
    (LipschitzWith.const (x 0 i)).lipschitzOnWith.absolutelyContinuousOnInterval
  refine ⟨v, hconst.fun_add (hI.absolutelyContinuousOnInterval_intervalIntegral (by simp)), ?_, ?_⟩
  · intro s hs
    have hsi := hx s hs
    have he := congrFun hsi.2 i
    rw [Pi.add_apply, eval_integral (fun j => hsi.1.eval j), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hs.1] at he
    exact he.symm
  · filter_upwards [hI.ae_hasDerivAt_integral] with s hs hst
    exact (hs (by rwa [uIcc_of_le T.coe_nonneg]) 0 (by simp)).const_add _

/-- The squared Euclidean distance multiplied by exp(t) is nonincreasing.
This estimate applies to every finite-horizon solution of the integral equation. -/
theorem contracts {l c : ℝ} (hl : 1 ≤ l) (hc : |c| ≤ 1/2) (u : Input 1)
    (x y : ℝ → State 2) (s t : ℝ≥0) (hst : s ≤ t)
    (hx : SolvesThrough (law l c).field u x t) (hy : SolvesThrough (law l c).field u y t) :
    euclideanDist (x t) (y t) ≤ exp (-((t : ℝ) - s) / 2) * euclideanDist (x s) (y s) := by
  obtain ⟨x₀, ax, ex, dx⟩ := coordinate_primitive hx 0
  obtain ⟨x₁, az, ez, dz⟩ := coordinate_primitive hx 1
  obtain ⟨y₀, ay, ey, dy⟩ := coordinate_primitive hy 0
  obtain ⟨y₁, aw, ew, dw⟩ := coordinate_primitive hy 1
  let X := x₀ - y₀
  let Z := x₁ - y₁
  let E := fun b => exp b * (X b * X b + Z b * Z b)
  have hsub : uIcc (s:ℝ) t ⊆ uIcc 0 t := by
    rw [uIcc_of_le (show (s:ℝ) ≤ t from hst), uIcc_of_le t.coe_nonneg]
    exact Icc_subset_Icc_left s.coe_nonneg
  have aX := (ax.sub ay).mono hsub
  have aZ := (az.sub aw).mono hsub
  have aexp : AbsolutelyContinuousOnInterval exp s t := by
    obtain ⟨K,hK⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith
      (by norm_num) (convex_Icc (min (s:ℝ) t) (max (s:ℝ) t)) isCompact_Icc
    exact hK.absolutelyContinuousOnInterval
  have hE : AbsolutelyContinuousOnInterval E s t :=
    aexp.fun_mul ((aX.fun_mul aX).fun_add (aZ.fun_mul aZ))
  have hder : ∀ᵐ b : ℝ, b ∈ uIoc (s:ℝ) t → deriv E b ≤ 0 := by
    filter_upwards [dx, dy, dz, dw] with b d₁ d₂ d₃ d₄ hb
    have hb' : b ∈ Icc (0:ℝ) t := by
      rw [uIoc_of_le (show (s:ℝ) ≤ t from hst)] at hb
      exact ⟨s.coe_nonneg.trans hb.1.le, hb.2⟩
    have bX : HasDerivAt X (-l * X b) b := by
      convert (d₁ hb').sub (d₂ hb') using 1
      simp [X, ex _ hb', ey _ hb']; ring
    have bZ : HasDerivAt Z (-Z b + c * signal u b * X b) b := by
      convert (d₃ hb').sub (d₄ hb') using 1
      simp [Z, X, ez _ hb', ew _ hb', ex _ hb', ey _ hb', signal]; ring
    have be := (Real.hasDerivAt_exp b).mul ((bX.mul bX).add (bZ.mul bZ))
    change deriv (exp * (X * X + Z * Z)) b ≤ 0
    rw [be.deriv]
    simp only [Pi.add_apply, Pi.mul_apply]
    have hcoef : |c * signal u b| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul hc (signal_bound u b) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have cross : 2*(c * signal u b)*X b*Z b ≤ X b^2 + Z b^2 := by
      calc
        _ ≤ |2*(c * signal u b)*X b*Z b| := le_abs_self _
        _ ≤ 2 * 1 * |X b| * |Z b| := by
          simp only [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; gcongr
          simpa only [abs_mul] using hcoef
        _ ≤ _ := by nlinarith [sq_nonneg (|X b| - |Z b|), sq_abs (X b), sq_abs (Z b)]
    rw [← mul_add]
    apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg (X b))]
  have hle : E t ≤ E s := by
    have h0 : ∫ b in (s:ℝ)..(t:ℝ), deriv E b ≤ 0 := by
      rw [intervalIntegral.integral_of_le (show (s:ℝ) ≤ t from hst)]
      apply integral_nonpos_of_ae
      apply (ae_restrict_iff' measurableSet_Ioc).mpr
      simpa [uIoc_of_le (show (s:ℝ) ≤ t from hst)] using hder
    linarith [hE.integral_deriv_eq_sub]
  have es (b : ℝ) (hb : b ∈ Icc (0:ℝ) t) :
      E b = exp b * euclideanDist (x b) (y b)^2 := by
    unfold euclideanDist
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
    simp [E, X, Z, ex _ hb, ey _ hb, ez _ hb, ew _ hb, Fin.sum_univ_two, pow_two]
  rw [es _ ⟨t.coe_nonneg, le_rfl⟩, es _ ⟨s.coe_nonneg, hst⟩] at hle
  have hfactor : exp (-(t-s:ℝ)/2)^2 * exp (t:ℝ) = exp (s:ℝ) := by
    rw [sq, ← exp_add, ← exp_add]; congr 1; ring
  have hsquare : euclideanDist (x t) (y t)^2 ≤
      (exp (-((t:ℝ)-s)/2) * euclideanDist (x s) (y s))^2 := by
    apply le_of_mul_le_mul_left (a := exp (t:ℝ)) _ (exp_pos _)
    rw [mul_pow]
    calc
      _ ≤ exp (s:ℝ) * euclideanDist (x s) (y s)^2 := hle
      _ = _ := by rw [← hfactor]; ring
  have hnonneg : 0 ≤ exp (-((t:ℝ)-s)/2) * euclideanDist (x s) (y s) :=
    mul_nonneg (exp_pos _).le (Real.sqrt_nonneg _)
  nlinarith only [hsquare, hnonneg, Real.sqrt_nonneg (∑ i, (x (t:ℝ) i - y (t:ℝ) i)^2)]

/-- The manuscript's normalized physical unit, including arbitrary solutions,
measurable controls and the Euclidean contraction on every subinterval. -/
def normalizedUnit (l c : ℝ) (hl : 1 ≤ l) (hl' : l ≤ 2) (hc : |c| ≤ 1/2) :
    NormalizedUnit 2 1 where
  toUnitLaw := law l c
  drift_holo := (law_analytic hl hl' hc).1
  actuator_holo := (law_analytic hl hl' hc).2.1
  readout_holo := (law_analytic hl hl' hc).2.2
  drift_rest := by ext i; fin_cases i <;> simp [law]
  readout_rest := rfl
  trajectory p _ u := statePath l c p u
  initial p _ u := path_initial l c p u
  solves p _ u := path_solves l c p u
  contracts u x y s t h _ _ hx hy := contracts hl hc u x y s t h hx hy
  invariant u x t hp hx := by
    let y := statePath l c (x 0) u
    have h := contracts hl hc u x y 0 t (zero_le _) hx (path_solves l c (x 0) u t)
    have hy : y 0 = x 0 := path_initial .. 
    change euclideanDist (x t) (y t) ≤ _ * euclideanDist (x 0) (y 0) at h
    rw [hy, show euclideanDist (x 0) (x 0) = 0 by simp [euclideanDist], mul_zero] at h
    unfold euclideanDist at h
    have heq : x (t:ℝ) = y (t:ℝ) := by
      have hs : (∑ i, (x (t:ℝ) i - y (t:ℝ) i)^2) = 0 := by
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ ∑ i, (x (t:ℝ) i - y (t:ℝ) i)^2),
          Real.sqrt_nonneg (∑ i, (x (t:ℝ) i - y (t:ℝ) i)^2)]
      ext i
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x (t:ℝ) j - y (t:ℝ) j))).mp hs i (Finset.mem_univ i)
      nlinarith
    rw [heq]
    exact path_in_cube hl hc hp u t.coe_nonneg

end PredictiveMemory.Bilinear
