import PredictiveMemory.CubicDesignAtScale

noncomputable section
open Real Filter Finset
namespace PredictiveMemory.CubicExperiment.Packing

/-- A coarse upper bound on the finite number of leaves, sufficient for
both absolute approximation errors and the coefficient budget. -/
theorem count_upper_eventually {a : ℝ} (s : Scales a) :
    ∀ᶠ N : ℕ in atTop,
      (count (2/100) (margin N) (width s N) s.k : ℝ) ≤ (N:ℝ)^(2*(s.k+1)) := by
  have lg := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  filter_upwards [lg,eventually_ge_atTop 2] with N hlog hn
  have np : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have n1 : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have t1 : 1 ≤ margin N := one_le_pow₀ hlog
  have cap (j : ℕ) (hj : j ≤ s.k) :
      (capacity (available (2/100) (width s N) j) (margin N) (width s N j):ℝ) ≤ (N:ℝ)^2 := by
    have wp : 0 < width s N j := rpow_pos_of_pos np _
    have av : available (2/100) (width s N) j ∈ Set.Icc (0:ℝ) 1 := by
      cases j with
      | zero => norm_num [available]
      | succ i =>
        have pow := rpow_le_one_of_one_le_of_nonpos n1 (neg_nonpos.mpr ((SpatialBell.width_exponents_lt_two s i (by omega)).1.trans' (by norm_num : (0:ℝ) ≤ 1)))
        change (0:ℝ) ≤ width s N i/2 ∧ width s N i/2 ≤ 1
        exact ⟨by unfold width; positivity,by unfold width; linarith only [pow]⟩
    have wl := SpatialBell.width_lower s n1 (j:=j) hj
    rw [rpow_neg np.le,rpow_two] at wl
    have wbig := (inv_le_iff_one_le_mul₀ (pow_pos np 2)).mp wl
    have price : 0 < 40*margin N*width s N j := by positivity [zero_lt_one.trans_le t1]
    apply (Nat.floor_le (div_nonneg av.1 price.le)).trans ((div_le_iff₀ price).mpr ?_)
    have p := mul_le_mul_of_nonneg_right t1 (mul_nonneg (sq_nonneg (N:ℝ)) wp.le)
    nlinarith only [av.2,wbig,p]
  rw [count,Nat.cast_prod]
  calc ∏ i ∈ range (s.k+1),(capacity (available (2/100) (width s N) i) (margin N) (width s N i):ℝ)
      ≤ ∏ _ ∈ range (s.k+1),(N:ℝ)^2 := prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j hj => cap j (by have := mem_range.mp hj; omega))
    _ = _ := by simp [pow_mul]

end PredictiveMemory.CubicExperiment.Packing
