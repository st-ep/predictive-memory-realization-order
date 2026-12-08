import PredictiveMemory.Statements
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The first-error argument and fixed-degree register budget of Appendix G.
For the quantified exponent it suffices to fix the degree after fixing η. -/

noncomputable section
open Set Filter Real
open scoped Topology NNReal
namespace PredictiveMemory.Cubic

/-- The feedback estimate is only assumed under the strict earlier-time
bound. Closedness supplies a first threshold crossing on nonnegative time. -/
theorem first_error {e : ℝ≥0 → ℝ} {δ : ℝ} (hc : Continuous e)
    (step : ∀ t, (∀ s < t, e s < δ) → e t < δ) : ∀ t, e t < δ := by
  let S := {t | δ ≤ e t}
  have hS : IsClosed S := isClosed_le continuous_const hc
  intro t
  by_contra! hbad
  have hbelow : BddBelow S := ⟨0,fun _ _ => zero_le _⟩
  obtain ⟨hmem,hmin⟩ := hS.isLeast_csInf ⟨t,hbad⟩ hbelow
  exact (step _ (fun s hs => lt_of_not_ge (fun hn => hs.not_ge (hmin hn)))).not_ge hmem

/-- With H proportional to L, M=2B² and h=H/B², the summed mass
M(ChL²)^q is controlled by bounding L^(3q)/B^(2(q-1)).
When B ≥ L the O_q(LB) detailed records also fit in O_q(B²). -/
theorem fixed_degree_budget {η : ℝ} (hη : 0 < η) :
    ∃ q : ℕ, 2 ≤ q ∧ ∀ C : ℝ, 1 ≤ C → ∀ᶠ L : ℝ in atTop, ∃ B : ℕ,
      L ≤ B ∧ C * L^(3*q) ≤ (B:ℝ)^(2*(q-1)) ∧ C*(B:ℝ)^2 ≤ L^((3:ℝ)+η) := by
  let a := (3+η/2)/2
  have ha : 1 ≤ a := by dsimp [a]; linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (6/η)
  have hkη : 6 < (k:ℝ)*η := (div_lt_iff₀ hη).mp hk
  have hkpos : 0 < k := by
    have hk' : (0:ℝ)<k := lt_trans (div_pos (by norm_num) hη) hk
    exact_mod_cast hk'
  let q := k+1
  refine ⟨q, by dsimp [q]; omega, fun C hC => ?_⟩
  let b := a*(2*(k:ℝ))-3*(k+1)
  have hb : 0 < b := by dsimp [a,b]; nlinarith
  filter_upwards [eventually_ge_atTop (1:ℝ), (tendsto_rpow_atTop hb).eventually_ge_atTop C,
      (tendsto_rpow_atTop (half_pos hη)).eventually_ge_atTop (4*C)] with L hL hmass hsize
  let B := ⌈L ^ a⌉₊
  have hL' := zero_lt_one.trans_le hL
  have hpos := rpow_pos_of_pos hL' a
  have h1a := Real.one_le_rpow hL (zero_le_one.trans ha)
  have hlower : L^a ≤ B := Nat.le_ceil _
  have hupper : (B:ℝ) ≤ 2*(L^a) := (Nat.ceil_lt_add_one hpos.le).le.trans (by linarith)
  refine ⟨B, (by simpa using rpow_le_rpow_of_exponent_le hL ha : L ≤ L^a).trans hlower, ?_, ?_⟩
  · have hmass' : C ≤ L^b := hmass
    calc
      C*L^(3*q) ≤ L^b * L^(3*q) := mul_le_mul_of_nonneg_right hmass' (by positivity)
      _ = (L^a)^(2*(q-1)) := by
        simp only [← Real.rpow_natCast,← Real.rpow_add hL',← Real.rpow_mul hL'.le]
        congr 1
        simp only [q,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,b]
        ring
      _ ≤ _ := pow_le_pow_left₀ hpos.le hlower _
  · have hs : 4*C ≤ L^(η/2) := hsize
    calc
      C*(B:ℝ)^2 ≤ C*(2*(L^a))^2 := by gcongr
      _ = (4*C)*(L^a)^2 := by ring
      _ ≤ L^(η/2)*(L^a)^2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
      _ = _ := by
        rw [← Real.rpow_natCast (L^a) 2,← Real.rpow_mul hL'.le,← Real.rpow_add hL']
        congr 1
        dsimp [a]
        ring

end PredictiveMemory.Cubic
