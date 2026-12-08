import PredictiveMemory.CubicScore
import Mathlib.Tactic
import Mathlib.Data.Fintype.Pi

/-! Spatial packing for the finite write/read arrays. All nodes, including
terminal leaves, may use forty scaled widths; this changes only constants at
fixed depth and leaves room for the compact fixed-clock corrections. -/
noncomputable section
open Real Set
open scoped BigOperators
namespace PredictiveMemory.CubicExperiment.Packing

def available (root : ℝ) (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => root
  | j+1 => w j/2

def capacity (L T w : ℝ) : ℕ := ⌊L/(40*T*w)⌋₊

def count (root T : ℝ) (w : ℕ → ℝ) (k : ℕ) : ℕ :=
  ∏ j ∈ Finset.range (k+1), capacity (available root w j) T (w j)

def marker (lo T w : ℝ) (i : ℕ) := lo+(40*i+5)*T*w

def bridge (lo T w : ℝ) (i : ℕ) := marker lo T w i+10*T*w

def daughter (lo T w : ℝ) (i : ℕ) := marker lo T w i+20*T*w

/-- Reserve the entire proposed scaled slot inside the parent interval. -/
theorem slot_bounds {L T w : ℝ} (hT : 0 < T) (hw : 0 < w) (lo : ℝ)
    (i : Fin (capacity L T w)) :
    lo+5*T*w ≤ marker lo T w i ∧ daughter lo T w i+5*T*w ≤ lo+L := by
  have hcap : 0 < capacity L T w := Nat.zero_lt_of_lt i.isLt
  have hq : 0 ≤ L/(40*T*w) := by
    by_contra! h
    have hz := Nat.floor_eq_zero.mpr (lt_trans h zero_lt_one)
    exact hcap.ne' hz
  have hle : ((i.val+1:ℕ):ℝ) ≤ L/(40*T*w) :=
    (show ((i.val+1:ℕ):ℝ) ≤ (capacity L T w:ℝ) by exact_mod_cast i.isLt).trans (Nat.floor_le hq)
  have hspan := (le_div_iff₀ (by positivity : 0 < 40*T*w)).mp hle
  push_cast at hspan
  unfold daughter marker
  constructor
  · nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) hT.le) hw.le]
  · nlinarith [mul_pos hT hw]

theorem distinct_slots {T w : ℝ} (hT : 0 < T) (hw : 0 < w) (lo : ℝ) {i j : ℕ} (hij : i < j) :
    daughter lo T w i+10*T*w ≤ marker lo T w j := by
  have h : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  unfold daughter marker
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (mul_nonneg hT.le hw.le),mul_pos hT hw]

private theorem capacity_lower {L T w : ℝ} (h : 2 ≤ L/(40*T*w)) :
    L/(80*T*w) ≤ (capacity L T w : ℝ) := by
  have ht := Nat.lt_floor_add_one (L/(40*T*w))
  have eqn : L/(80*T*w) = (L/(40*T*w))/2 := by ring
  rw [eqn]
  unfold capacity
  linarith

/-- Exact product bound after rounding every branching factor to an integer.
The cancellation of all intermediate widths leaves the single inverse finest
width and one factor of T per level. -/
theorem count_lower {root T : ℝ} {w : ℕ → ℝ} (hr : 0 < root) (hT : 0 < T) (hw : ∀ j, 0 < w j) (k : ℕ)
    (hfit : ∀ j ≤ k, 2 ≤ available root w j/(40*T*w j)) :
    root/((80*T)^(k+1)*(2:ℝ)^k*w k) ≤ count root T w k := by
  induction k with
  | zero =>
    simpa [count,available,mul_assoc] using capacity_lower (hfit 0 le_rfl)
  | succ k ih =>
    have prev := ih (fun j hj => hfit j (Nat.le_succ_of_le hj))
    have next := capacity_lower (hfit (k+1) le_rfl)
    simp only [available] at next
    have hp := hw k
    have hp' := hw (k+1)
    have hm := mul_le_mul prev next (by positivity) (Nat.cast_nonneg _)
    calc
      _ = (root/((80*T)^(k+1)*(2:ℝ)^k*w k))*((w k/2)/(80*T*w (k+1))) := by
        rw [pow_succ (80*T),pow_succ (2:ℝ)]
        field_simp [hp.ne',hp'.ne']
      _ ≤ _ := hm
      _ = _ := by simp [count,Finset.prod_range_succ,available]

/-- The finite arrays may index leaves by one natural index, with an actual
choice of child slot at every level. -/
def coordinates (root T : ℝ) (w : ℕ → ℝ) (k : ℕ) :
    Fin (count root T w k) ≃ ((j : Fin (k+1)) → Fin (capacity (available root w j) T (w j))) :=
  (Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_pi,Fintype.card_fin,count]
    exact Fin.prod_univ_eq_prod_range (fun i => capacity (available root w i) T (w i)) (k+1))).symm


/-- A child branch is selected by the actual finite mixed-radix coordinates
of its leaf, with arbitrary zero values beyond the last level. -/
def route (root T : ℝ) (w : ℕ → ℝ) (k : ℕ) (l : Fin (count root T w k)) (j : ℕ) : ℕ :=
  if hj : j ≤ k then ((coordinates root T w k l) ⟨j,Nat.lt_succ_of_le hj⟩).val else 0

theorem route_lt (root T : ℝ) (w : ℕ → ℝ) (k : ℕ) (l : Fin (count root T w k)) {j : ℕ} (hj : j ≤ k) :
    route root T w k l j < capacity (available root w j) T (w j) := by
  unfold route
  rw [dif_pos hj]
  exact Fin.isLt _

/-- Left endpoint at each generation; children occupy the middle half
of their parent's daughter width. -/
def lower (rootLo T : ℝ) (w : ℕ → ℝ) (p : ℕ → ℕ) : ℕ → ℝ
  | 0 => rootLo
  | j+1 => daughter (lower rootLo T w p j) T (w j) (p j)-w j/4

def nodeInterval (rootLo root T : ℝ) (w : ℕ → ℝ) (p : ℕ → ℕ) (j : ℕ) :=
  Icc (lower rootLo T w p j) (lower rootLo T w p j + available root w j)

theorem next_interval (rootLo root T : ℝ) (w : ℕ → ℝ) (p : ℕ → ℕ) (j : ℕ) :
    nodeInterval rootLo root T w p (j+1) =
      let c := daughter (lower rootLo T w p j) T (w j) (p j)
      Icc (c-w j/4) (c+w j/4) := by
  dsimp only [nodeInterval,lower,available]
  congr 1; ring

theorem nested_interval {rootLo root T : ℝ} {w : ℕ → ℝ} (hT : 1 ≤ T) (hw : ∀ j, 0 < w j)
    (p : ℕ → ℕ) (j : ℕ) (hp : p j < capacity (available root w j) T (w j)) :
    nodeInterval rootLo root T w p (j+1) ⊆ nodeInterval rootLo root T w p j := by
  rw [next_interval]
  have hT₀ : 0 < T := by linarith
  obtain ⟨h₁,h₂⟩ := slot_bounds hT₀ (hw j) (lower rootLo T w p j)
    (⟨p j,hp⟩ : Fin (capacity (available root w j) T (w j)))
  apply Icc_subset_Icc
  · unfold daughter
    dsimp only at h₁ h₂
    nlinarith [mul_nonneg (sub_nonneg.mpr hT) (hw j).le,hw j]
  · dsimp only at h₂
    nlinarith [mul_nonneg (sub_nonneg.mpr hT) (hw j).le,hw j]

theorem branch_nested {rootLo root T : ℝ} {w : ℕ → ℝ} (hT : 1 ≤ T) (hw : ∀ j, 0 < w j)
    (k : ℕ) (l : Fin (count root T w k)) {j q : ℕ} (hj : j ≤ q) (hq : q ≤ k) :
    nodeInterval rootLo root T w (route root T w k l) q ⊆ nodeInterval rootLo root T w (route root T w k l) j := by
  induction q, hj using Nat.le_induction with
  | base => exact Subset.rfl
  | succ q hj ih =>
    exact (nested_interval hT hw _ q (route_lt root T w k l (by omega))).trans (ih (by omega))

/-- An actual score design with the packed centers and exactly the counted
population of leaves. Time kernels and the bell are free choices here. -/
def design (rootLo root T : ℝ) (w : ℕ → ℝ) (hw : ∀ j, 0 < w j) (k : ℕ) (hk : 0 < k)
    (hS : 0 < count root T w k) (hT : 0 < T)
    (B E H κ : ℝ → ℝ) (hB : Continuous B) (hE : Continuous E) (hH : Continuous H) (hκ : Continuous κ) :
    ScoreDesign k (count root T w k) where
  depth_pos := hk
  leaves_pos := hS
  width := w
  width_pos j _ := hw j
  marker l j := let p := route root T w k l; marker (lower rootLo T w p j) T (w j) (p j)
  bridge l j := let p := route root T w k l; bridge (lower rootLo T w p j) T (w j) (p j)
  daughter l j := let p := route root T w k l; daughter (lower rootLo T w p j) T (w j) (p j)
  velocityWidth := T*w 0
  velocityWidth_pos := mul_pos hT (hw 0)
  bell := B
  span := E
  delay := H
  smoothing := κ
  bell_cont := hB
  span_cont := hE
  delay_cont := hH
  smoothing_cont := hκ

end PredictiveMemory.CubicExperiment.Packing
