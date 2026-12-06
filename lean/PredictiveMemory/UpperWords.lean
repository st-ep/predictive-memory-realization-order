import PredictiveMemory.UpperHolomorphic
import Mathlib.Analysis.Complex.OperatorNorm

/-! Uniform Cauchy estimates on all chronological differential words. -/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped BigOperators NNReal

namespace PredictiveMemory.Upper

def complexTube (n : ℕ) (r : ℝ) : Set (CState n) :=
  ⋃ x : Control n, ball (complexify x.val) r

theorem complexTube_open (n : ℕ) (r : ℝ) : IsOpen (complexTube n r) :=
  isOpen_iUnion fun _ => isOpen_ball

theorem complexTube_subset {n : ℕ} {a b : ℝ} (h : a ≤ b) : complexTube n a ⊆ complexTube n b := by
  rintro z hz
  obtain ⟨x,hx⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨x, hx.trans_le h⟩

theorem complexTube_in_model {n : ℕ} {r : ℝ} (hr : r ≤ 1/4) : complexTube n r ⊆ tube n := by
  intro z hz
  obtain ⟨x,hx⟩ := mem_iUnion.mp hz
  exact ball_subset_tube x.property (hx.trans_le hr)

theorem ball_add_radius {n : ℕ} {r δ : ℝ} {z : CState n} (hz : z ∈ complexTube n r) :
    ball z δ ⊆ complexTube n (r+δ) := by
  obtain ⟨x,hx⟩ := mem_iUnion.mp hz
  intro w hw
  apply mem_iUnion.mpr
  refine ⟨x, (dist_triangle w z (complexify x.val)).trans_lt ?_⟩
  change dist z (complexify x.val) < r at hx
  change dist w z < δ at hw
  linarith

def realComponent {n m : ℕ} (U : NormalizedUnit n m) (j : Fin (m+1)) (i : Fin n) : State n → ℝ :=
  Fin.cases (fun x => U.drift x i) (fun k x => U.actuator k x i) j

theorem component_normalized {n m : ℕ} (U : NormalizedUnit n m) (j : Fin (m+1)) (i : Fin n) :
    HasNormalizedExtension (realComponent U j i) := by
  cases j using Fin.cases with
  | zero => exact U.drift_holo i
  | succ k => exact U.actuator_holo k i

def complexComponent {n m : ℕ} (U : NormalizedUnit n m) (j : Fin (m+1)) (i : Fin n) :
    CState n → ℂ := (component_normalized U j i).choose

theorem complexComponent_spec {n m : ℕ} (U : NormalizedUnit n m) (j : Fin (m+1)) (i : Fin n) :
    DifferentiableOn ℂ (complexComponent U j i) (tube n) ∧
    (∀ z ∈ tube n, ‖complexComponent U j i z‖ ≤ 20) ∧
    (∀ x ∈ cube n, complexComponent U j i (complexify x) = realComponent U j i x) :=
  (component_normalized U j i).choose_spec

def basis {n : ℕ} (i : Fin n) : CState n := Pi.single i 1

theorem norm_basis {n : ℕ} (i : Fin n) : ‖basis i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  by_cases h : j=i
  · subst j; simp [basis]
  · simp [basis, h]

def derivAlong {n m : ℕ} (U : NormalizedUnit n m) (j : Fin (m+1)) (g : CState n → ℂ)
    (z : CState n) : ℂ :=
  ∑ i, complexComponent U j i z * fderiv ℂ g z (basis i)

def wordOp {n m : ℕ} (U : NormalizedUnit n m) : List (Fin (m+1)) → (CState n → ℂ) → CState n → ℂ
  | [], g => g
  | j :: w, g => derivAlong U j (wordOp U w g)

/-- Losing δ of complex tube radius controls one directional derivative. -/
theorem one_radius_loss {n m : ℕ} (U : NormalizedUnit n m) (j : Fin (m+1))
    {g : CState n → ℂ} {B r δ : ℝ} (_hr : 0<r) (hδ : 0<δ) (hc : r+δ≤1/4)
    (hG : DifferentiableOn ℂ g (complexTube n (r+δ))) (hB : ∀ z ∈ complexTube n (r+δ), ‖g z‖≤B) :
    DifferentiableOn ℂ (derivAlong U j g) (complexTube n r) ∧
      ∀ z ∈ complexTube n r, ‖derivAlong U j g z‖ ≤ (40*n/δ)*B := by
  have hs := complexTube_subset (n:=n) (show r≤r+δ by linarith)
  constructor
  · unfold derivAlong
    exact DifferentiableOn.fun_sum fun i _ => ((complexComponent_spec U j i).1.mono
      ((complexTube_in_model (by linarith : r≤1/4)))).mul
        ((holo_direction (complexTube_open n _) hG hB _ (norm_basis i)).mono hs)
  intro z hz
  have zd := ball_add_radius (δ:=δ) hz
  have hBz := hB z (hs hz)
  have hmaps : MapsTo g (ball z δ) (closedBall (g z) (2*B)) := by
    intro x hx
    change dist _ _ ≤ _
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hB x (zd hx)])
  have hd := Complex.norm_fderiv_le_div_of_mapsTo_ball (hG.mono zd) hmaps hδ
  calc
    _ ≤ ∑ i, ‖complexComponent U j i z * fderiv ℂ g z (basis i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, 20*(2*B/δ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      apply mul_le_mul ((complexComponent_spec U j i).2.1 z (complexTube_in_model (by linarith) hz))
        _ (norm_nonneg _) (by norm_num)
      exact ((fderiv ℂ g z).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) (norm_basis i)).trans hd)
    _ = _ := by simp; ring

/-- Iterated application consumes one equal radius loss per field factor. -/
theorem word_radius_loss {n m : ℕ} (U : NormalizedUnit n m) (w : List (Fin (m+1)))
    {g : CState n → ℂ} {r δ B : ℝ} (hr : 0<r) (hδ : 0<δ) (hc : r+w.length*δ≤1/4)
    (hg : DifferentiableOn ℂ g (complexTube n (r+w.length*δ)))
    (hb : ∀ z ∈ complexTube n (r+w.length*δ), ‖g z‖≤B) :
    DifferentiableOn ℂ (wordOp U w g) (complexTube n r) ∧
      ∀ z ∈ complexTube n r, ‖wordOp U w g z‖ ≤ (40*n/δ)^w.length*B := by
  induction w generalizing r with
  | nil => simpa [wordOp] using And.intro hg hb
  | cons j w ih =>
    have he : r + ((j::w).length:ℝ)*δ = r+δ+w.length*δ := by simp; ring
    rw [he] at hc hg hb
    obtain ⟨hd,hb'⟩ := ih (r:=r+δ) (by linarith) hc hg hb
    have hshort : r+δ ≤ 1/4 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) w.length) hδ.le]
    obtain ⟨hD,hB⟩ := one_radius_loss U j hr hδ hshort hd hb'
    exact ⟨hD, fun z hz => (hB z hz).trans_eq (by simp [pow_succ];ring)⟩

/-- Uniform word bound on the real cube for the normalized physical fields. -/
theorem coordinate_word_bound {n m : ℕ} (U : NormalizedUnit n m) (w : List (Fin (m+1)))
    (hw : 0 < w.length) (b : Fin n) (x : Control n) :
    ‖wordOp U w (fun z => z b) (complexify x.val)‖ ≤ 2*(320*n*w.length:ℝ)^w.length := by
  have hk : 0 < (w.length:ℝ) := by exact_mod_cast hw
  let δ : ℝ := 1/(8*w.length)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have he : 1/8 + (w.length:ℝ)*δ = 1/4 := by dsimp [δ]; field_simp; ring
  have hnorm (z : CState n) (hz : z ∈ complexTube n (1/8+w.length*δ)) : ‖z b‖≤2 := by
    obtain ⟨y,hy,hd⟩ := complexTube_in_model he.le hz
    have h := norm_add_le (z b - (y b : ℂ)) (y b : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h
    linarith [hd b, hy b]
  have h := (word_radius_loss U w (g:=fun z=>z b) (r:=1/8) (by norm_num) hδ he.le
    (by fun_prop) hnorm).2
  have hx : complexify x.val ∈ complexTube n (1/8) := mem_iUnion.mpr ⟨x, mem_ball_self (by norm_num)⟩
  apply (h _ hx).trans_eq
  have heq : 40*(n:ℝ)/δ = 320*n*w.length := by dsimp [δ]; field_simp; ring
  rw [heq, mul_comm]

/-- Every coordinate word is bounded and holomorphic on a fixed neighborhood of the cube. -/
theorem coordinate_word_regular {n m : ℕ} (U : NormalizedUnit n m)
    (w : List (Fin (m+1))) (b : Fin n) :
    ∃ B : ℝ, DifferentiableOn ℂ (wordOp U w (fun z => z b)) (complexTube n (1/8)) ∧
      ∀z∈complexTube n (1/8), ‖wordOp U w (fun z => z b) z‖ ≤ B := by
  let δ : ℝ := 1/(8*(w.length+1:ℝ))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hc : 1/8 + (w.length:ℝ)*δ ≤ 1/4 := by
    dsimp [δ]
    have hp : 0 < 8*((w.length:ℝ)+1) := by positivity
    rw [mul_one_div, ←le_sub_iff_add_le', div_le_iff₀ hp]
    linarith
  apply Exists.intro _
  apply word_radius_loss U w (r:=1/8) (B:=2) (by norm_num) hδ hc (by fun_prop)
  intro z hz
  obtain ⟨y,hy,hd⟩ := complexTube_in_model hc hz
  have h := norm_add_le (z b - (y b : ℂ)) (y b : ℂ)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h
  linarith [hd b, hy b]

/-- Schwarz bounds the real restriction of a bounded holomorphic observable. -/
theorem restriction_lipschitz {n : ℕ} {g : CState n → ℂ} {r B : ℝ} (hr : 0<r)
    (hg : DifferentiableOn ℂ g (complexTube n r)) (hb : ∀ z∈complexTube n r, ‖g z‖ ≤ B) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun x => (g (complexify x)).re) (cube n) := by
  have balls (x : State n) (hx : x∈cube n) : ball (complexify x) r ⊆ complexTube n r :=
    fun _ hz => mem_iUnion.mpr ⟨⟨x,hx⟩, hz⟩
  have center (x : State n) (hx : x∈cube n) := balls x hx (mem_ball_self hr)
  have hB : 0≤B := (norm_nonneg _).trans (hb _ (center 0 (zero_mem_cube n)))
  refine ⟨⟨2*B/r, by positivity⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [←complexify_dist x y]
  apply (Complex.reCLM.lipschitz.dist_le_mul _ _).trans
  have bound {z : CState n} (hz : z∈complexTube n r) : dist (g z) (g (complexify y)) ≤ 2*B := by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hb z hz, hb _ (center y hy)])
  have hR : ‖Complex.reCLM‖₊ = 1 := Complex.reCLM_nnnorm
  rw [hR]
  simp only [NNReal.coe_one, one_mul, NNReal.coe_mk]
  by_cases hd : dist (complexify x) (complexify y) < r
  · exact Complex.dist_le_div_mul_dist_of_mapsTo_ball (hg.mono (balls y hy))
      (fun z hz => bound (balls y hy hz)) hd
  · exact (bound (center x hx)).trans (by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      gcongr
      exact le_of_not_gt hd)

end PredictiveMemory.Upper
