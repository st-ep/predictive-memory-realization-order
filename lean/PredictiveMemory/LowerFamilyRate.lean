import PredictiveMemory.LowerFamilyJoint
import PredictiveMemory.TheoremAAssembly

/-! Dimension and signal estimates for the concrete one-input family. The
parameter n counts transverse coordinates, hence the exponent uses n+1. -/
noncomputable section
open Real Filter
namespace PredictiveMemory.LowerFamily

theorem scaled_index_count (n k : ℕ) (hk : 0<k) :
    ((1/(4*((n:ℝ)+1)))^(n+1))*(k:ℝ)^(n+1) ≤ Fintype.card (Index n k) ∧
    (Fintype.card (Index n k):ℝ) ≤ 3^(n+1)*(k:ℝ)^(n+1) := by
  obtain ⟨hl,hu⟩ := index_count n k hk
  have hw : k < (width n k+1)*(4*(n+1)) := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0<4*(n+1))).1
    rw [← Nat.div_div_eq_div_mul]; exact Nat.lt_succ_self _
  have hwr : (k:ℝ) ≤ ((width n k:ℝ)+1)*(4*((n:ℝ)+1)) := by exact_mod_cast hw.le
  constructor
  · rw [← mul_pow,one_div,inv_mul_eq_div]
    apply (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity)).2 hwr) _).trans
    exact_mod_cast hl
  · have h3 : k+k/4+1 ≤ 3*k := by omega
    rw [← mul_pow]
    exact_mod_cast hu.trans (Nat.pow_le_pow_left h3 _)

theorem indexed_of_physical_spheres (n : ℕ) {C : ℝ} (hC : 0<C)
    (h : ∀ᶠ k : ℕ in atTop, ∃ (hk : 0<k) (g : ℝ),
      exp (-(C * (Fintype.card (Index n k):ℝ)^2*k)) ≤ g ∧
      Nonempty (ObservableSphere (population n k hk) (N n k) g)) :
    IndexedScalarExperiments (n+1) := by
  let A := log 2 * (1/(4*((n:ℝ)+1)))^(n+1)
  let B := C*(3^(n+1):ℝ)^2
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp h
  refine ⟨A,B,by dsimp [A]; positivity,by dsimp [B]; positivity,k₀,?_⟩
  intro k hk
  obtain ⟨hpos,g,hg,hsp⟩ := hk₀ k hk
  let d := Fintype.card (Index n k)
  have hN : (N n k:ℝ) = (2:ℝ)^d := by exact_mod_cast sign_count (Index n k)
  obtain ⟨hl,hu⟩ := scaled_index_count n k hpos
  refine ⟨population n k hpos,N n k,g,?_,?_,hsp⟩
  · rw [hN]
    apply le_trans _ (log_le_log (by positivity : 0<(2:ℝ)^d) (le_add_of_nonneg_left zero_le_one))
    rw [log_pow]; dsimp [A]
    nlinarith [mul_le_mul_of_nonneg_left hl (show 0≤log 2 by positivity)]
  · apply le_trans _ hg
    apply exp_le_exp.mpr
    apply neg_le_neg
    have h2 := pow_le_pow_left₀ (by positivity) hu 2
    have he : (k:ℝ)^(2*(n+1)+1) = ((k:ℝ)^(n+1))^2*k := by
      rw [pow_succ,Nat.mul_comm 2 (n+1),pow_mul]
    rw [he]; dsimp [B]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC.le) (Nat.cast_nonneg (α:=ℝ) k)]
end PredictiveMemory.LowerFamily
