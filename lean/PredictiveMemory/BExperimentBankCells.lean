import PredictiveMemory.BExperimentBankPacking

/-! Packed slots have disjoint allocations for distinct siblings. A point in
a descendant slot is in its parent's daughter interval, hence it cannot affect
a marker or bridge in that parent. -/
noncomputable section
open Real Set
namespace PredictiveMemory.CubicExperiment.Packing

def allocation (lo T w : ℝ) (i : ℕ) : Set ℝ :=
  Icc (marker lo T w i-5*T*w) (marker lo T w i+30*T*w)

theorem allocation_inside {lo L T w : ℝ} (hT : 0 < T) (hw : 0 < w)
    (i : Fin (capacity L T w)) : allocation lo T w i ⊆ Icc lo (lo+L) := by
  have hL : 0 ≤ L/(40*T*w) := by
    by_contra! h
    exact (Nat.zero_lt_of_lt i.isLt).ne' (Nat.floor_eq_zero.mpr (h.trans zero_lt_one))
  have hi : ((i.val+1:ℕ):ℝ) ≤ L/(40*T*w) :=
    (show ((i.val+1:ℕ):ℝ) ≤ (capacity L T w:ℝ) by exact_mod_cast i.isLt).trans (Nat.floor_le hL)
  have hspan := (le_div_iff₀ (by positivity : 0 < 40*T*w)).mp hi
  push_cast at hspan
  apply Icc_subset_Icc <;> unfold marker
  · nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) hT.le) hw.le]
  · nlinarith [mul_pos hT hw]

theorem sibling_separation {T w lo x : ℝ} (hT : 0 < T) (hw : 0 < w) {i j : ℕ}
    (hx : x ∈ allocation lo T w i) (hy : x ∈ allocation lo T w j) : i=j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hy hx (Nat.le_of_not_ge hij)).symm
  by_contra! hn
  have hlt : i < j := lt_of_le_of_ne hij hn
  have hd : (i:ℝ)+1 ≤ j := by exact_mod_cast hlt
  obtain ⟨h₁,h₂⟩ := hx
  obtain ⟨h₃,h₄⟩ := hy
  unfold marker at h₂ h₃
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (mul_pos hT hw).le,mul_pos hT hw]

private theorem next_inside_allocation {lo root T : ℝ} {w : ℕ → ℝ} (hT : 1 ≤ T)
    (hw : ∀ j, 0 < w j) (p : ℕ → ℕ) (j : ℕ) :
    nodeInterval lo root T w p (j+1) ⊆ allocation (lower lo T w p j) T (w j) (p j) := by
  rw [next_interval]
  unfold allocation daughter
  apply Icc_subset_Icc <;> nlinarith [mul_nonneg (sub_nonneg.mpr hT) (hw j).le,hw j]

theorem lower_congr (lo T : ℝ) (w : ℕ → ℝ) (p q : ℕ → ℕ) (j : ℕ)
    (h : ∀ i < j, p i=q i) : lower lo T w p j=lower lo T w q j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [lower,ih (fun i hi => h i (by omega)),h j (by omega)]

/-- A point in a chosen slot is also in each ancestor allocation. -/
theorem ancestor_allocation {lo root T : ℝ} {w : ℕ → ℝ} (hT : 1 ≤ T) (hw : ∀ j, 0 < w j)
    {k j n : ℕ} (l : Fin (count root T w k)) (hj : j ≤ n) (hn : n ≤ k) :
    let p := route root T w k l
    allocation (lower lo T w p n) T (w n) (p n) ⊆ allocation (lower lo T w p j) T (w j) (p j) := by
  dsimp only
  rcases hj.eq_or_lt with rfl | hj
  · exact Subset.rfl
  let p := route root T w k l
  have hfit := route_lt root T w k l hn
  have hsub := allocation_inside (lo:=lower lo T w p n) (by linarith : 0 < T) (hw n) ⟨p n,hfit⟩
  exact hsub.trans ((branch_nested (rootLo:=lo) hT hw k l (Nat.succ_le_of_lt hj) hn).trans
    (next_inside_allocation hT hw p j))

/-- If two occupied allocations overlap, every child index through their last
common depth agrees. This also handles multiple leaves sharing one marker. -/
theorem common_route {lo root T : ℝ} {w : ℕ → ℝ} (hT : 1 ≤ T) (hw : ∀ j, 0 < w j)
    {k i j : ℕ} (p q : Fin (count root T w k)) (hi : i ≤ k) (hj : j ≤ k) {x : ℝ}
    (hx : x ∈ allocation (lower lo T w (route root T w k p) i) T (w i) (route root T w k p i))
    (hy : x ∈ allocation (lower lo T w (route root T w k q) j) T (w j) (route root T w k q j)) :
    ∀ n ≤ min i j, route root T w k p n=route root T w k q n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hp := ancestor_allocation hT hw p (hn.trans (min_le_left ..)) hi hx
    have hq := ancestor_allocation hT hw q (hn.trans (min_le_right ..)) hj hy
    have he := lower_congr lo T w (route root T w k p) (route root T w k q) n
      (fun m hm => ih m hm (hm.le.trans hn))
    rw [he] at hp
    exact sibling_separation (by linarith) (hw n) hp hq

/-- Two distinct leaves have disjoint allocations at the last level. -/
theorem leaf_unique {lo root T : ℝ} {w : ℕ → ℝ} (hT : 1 ≤ T) (hw : ∀ j, 0 < w j)
    {k : ℕ} (p q : Fin (count root T w k)) {x : ℝ}
    (hx : x ∈ allocation (lower lo T w (route root T w k p) k) T (w k) (route root T w k p k))
    (hy : x ∈ allocation (lower lo T w (route root T w k q) k) T (w k) (route root T w k q k)) : p=q := by
  have hr := common_route hT hw p q le_rfl le_rfl hx hy
  apply (coordinates root T w k).injective
  funext i
  apply Fin.ext
  simpa [route,dif_pos (Nat.lt_succ_iff.mp i.isLt)] using hr i.val (by simpa using Nat.lt_succ_iff.mp i.isLt)

end PredictiveMemory.CubicExperiment.Packing
