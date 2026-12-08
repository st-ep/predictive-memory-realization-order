import PredictiveMemory.BExperimentBankCells

/-! Marker, bridge and payload neighborhoods of the packed tree. Different
nodes cannot use one another's prepared patches, including at different depths. -/
noncomputable section
open Real Set
namespace PredictiveMemory.CubicExperiment.Packing

inductive Site where
  | marker
  | bridge
  | leaf
  deriving DecidableEq

def permitted (k depth : ℕ) : Site → Prop
  | .marker | .bridge => depth < k
  | .leaf => depth = k

/-- The first two site ranges include the whole marker correction and the
quiet bridge plateau. The payload range includes both of its compensators. -/
def siteBand (lo T w : ℝ) (i : ℕ) : Site → Set ℝ
  | .marker => Icc (marker lo T w i-5*T*w) (marker lo T w i+7*T*w)
  | .bridge => Icc (bridge lo T w i-2*T*w) (bridge lo T w i+2*T*w)
  | .leaf => Icc (daughter lo T w i-2*T*w) (daughter lo T w i+5*T*w)

theorem siteBand_subset {lo T w : ℝ} (hT : 0 < T) (hw : 0 < w) (i : ℕ) (s : Site) :
    siteBand lo T w i s ⊆ allocation lo T w i := by
  cases s <;> apply Icc_subset_Icc <;> dsimp only [bridge,daughter] <;> nlinarith [mul_pos hT hw]

private theorem same_node_kind {lo T w x : ℝ} (hT : 0 < T) (hw : 0 < w) {i : ℕ}
    (s₁ s₂ : Site) (hx : x ∈ siteBand lo T w i s₁) (hy : x ∈ siteBand lo T w i s₂) : s₁=s₂ := by
  cases s₁ <;> cases s₂ <;> try rfl
  all_goals
    change _ ≤ x ∧ x ≤ _ at hx hy
    obtain ⟨h₁,h₂⟩ := hx
    obtain ⟨h₃,h₄⟩ := hy
    simp only [bridge,daughter] at *
    exfalso; nlinarith [mul_pos hT hw]

private theorem no_ancestor_site {lo T w x : ℝ} (hT : 1 ≤ T) (hw : 0 < w) {i : ℕ}
    (s : Site) (hs : s ≠ .leaf) (hx : x ∈ siteBand lo T w i s)
    (hy : x ∈ Icc (daughter lo T w i-w/4) (daughter lo T w i+w/4)) : False := by
  cases s with
  | leaf => exact hs rfl
  | marker =>
    change _ ≤ x ∧ x ≤ _ at hx
    have hh := hy.1
    unfold daughter at hh
    nlinarith [hx.2,mul_nonneg (sub_nonneg.mpr hT) hw.le]
  | bridge =>
    change _ ≤ x ∧ x ≤ _ at hx
    have hh := hy.1
    have he := hx.2
    unfold daughter at hh; unfold bridge at he
    nlinarith [mul_nonneg (sub_nonneg.mpr hT) hw.le]

def levelBand (lo root T : ℝ) (w : ℕ → ℝ) (k : ℕ) (l : Fin (count root T w k)) (j : ℕ) (s : Site) :=
  let p := route root T w k l
  siteBand (lower lo T w p j) T (w j) (p j) s

/-- In a complete finite tree, two site neighborhoods can intersect only
at the same node and for the same role. At a terminal site they select exactly
the same payload entry. -/
theorem unique_site {lo root T : ℝ} {w : ℕ → ℝ} (hT : 1 ≤ T) (hw : ∀ j, 0 < w j)
    {k i j : ℕ} (p q : Fin (count root T w k)) (si sj : Site) (hi : i ≤ k) (hj : j ≤ k)
    (hsi : permitted k i si) (hsj : permitted k j sj) {x : ℝ}
    (hx : x ∈ levelBand lo root T w k p i si) (hy : x ∈ levelBand lo root T w k q j sj) :
    i=j ∧ si=sj ∧ (∀ n ≤ i, route root T w k p n=route root T w k q n) ∧ (si=.leaf → p=q) := by
  have hT₀ : 0 < T := by linarith
  let rp := route root T w k p
  let rq := route root T w k q
  have h₁ := siteBand_subset hT₀ (hw i) (rp i) si hx
  have h₂ := siteBand_subset hT₀ (hw j) (rq j) sj hy
  have hr := common_route hT hw p q hi hj h₁ h₂
  have directional {i j : ℕ} (p q : Fin (count root T w k)) (si sj : Site)
      (hj : j ≤ k) (hsi : permitted k i si) (hx : x ∈ levelBand lo root T w k p i si)
      (hy : x ∈ levelBand lo root T w k q j sj) (hij : i < j) : False := by
    let rp := route root T w k p
    let rq := route root T w k q
    have hp := siteBand_subset hT₀ (hw i) (rp i) si hx
    have hq := siteBand_subset hT₀ (hw j) (rq j) sj hy
    have hre := common_route hT hw p q (hij.le.trans hj) hj hp hq
    have he (n) (hn : n ≤ i) : rp n=rq n := hre n (by simpa [min_eq_left hij.le] using hn)
    have hlow := lower_congr lo T w rp rq i (fun n hn => he n hn.le)
    have hslot := route_lt root T w k q hj
    have hat := allocation_inside (lo:=lower lo T w rq j) hT₀ (hw j) (⟨rq j,hslot⟩ : Fin _)
    have hnest := branch_nested (rootLo:=lo) hT hw k q (show i+1 ≤ j by omega) hj (hat hq)
    rw [next_interval] at hnest
    change x ∈ siteBand (lower lo T w rp i) T (w i) (rp i) si at hx
    rw [hlow,he i le_rfl] at hx
    exact no_ancestor_site hT (hw i) si (by rintro rfl; change i=k at hsi; omega) hx hnest
  have heq : i=j := le_antisymm (le_of_not_gt (directional q p sj si hi hsj hy hx))
    (le_of_not_gt (directional p q si sj hj hsi hx hy))
  subst j
  have he (n) (hn : n ≤ i) : rp n=rq n := hr n (by simpa using hn)
  have hlow := lower_congr lo T w rp rq i (fun n hn => he n hn.le)
  change x ∈ siteBand (lower lo T w rp i) T (w i) (rp i) si at hx
  rw [hlow,he i le_rfl] at hx
  refine ⟨rfl,same_node_kind hT₀ (hw i) si sj hx hy,he,?_⟩
  rintro rfl
  change i = k at hsi
  subst i
  exact leaf_unique hT hw p q h₁ h₂

end PredictiveMemory.CubicExperiment.Packing
