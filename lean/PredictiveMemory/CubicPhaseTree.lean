import PredictiveMemory.CubicPhaseDisplacements
import PredictiveMemory.CubicDesignAtScale

/-! A single finite table of polynomial spatial gates at each integer scale.
The table depends on the geometric widths, before any arm or input is chosen. -/
noncomputable section
open Real Set Filter Polynomial Finset
namespace PredictiveMemory.CubicExperiment.PhaseGate

structure Table {a : ℝ} (s : Scales a) (c A : ℝ) (N : ℕ) where
  formula : Fin s.k → Formula 5
  coefficients : ∀ j, (formula j).weights=weights
  degree : ∀ j i t, (((formula j).pol i t).natDegree:ℝ) ≤ (N:ℝ)^s.dStar
  bounded : ∀ j i t, ∀ x ∈ Icc (0:ℝ) 8, ‖((formula j).pol i t).eval (x:ℂ)‖ ≤ 2
  short : ∀ (j : Fin s.k) (x : Fin 5 → ℝ) (shift : ℝ),
    (∀ i, x i ∈ Icc (0:ℝ) 8) →
    (∀ i, x i ≤ 1000*(Packing.margin N)^2*Packing.width s N j) →
    |(formula j).argument shift x| ≤ 32 →
    |(formula j).eval shift x-SpatialBell.value c s.β₀ (N^3)
      (((formula j).argument shift x)/Packing.width s N (j+1))| ≤ (3^5+1)*(N:ℝ)^(-A)

theorem tables_eventually {a c A : ℝ} (s : Scales a) (hc : 0 < c) (hA : 0 < A)
    (small : ∀ m, ∑ j ∈ range m, SpatialBell.radius c s.β₀ j ≤ 1/4) :
    ∀ᶠ N : ℕ in atTop, Nonempty (Table s c A N) := by
  have single (j : Fin s.k) :=
    tendsto_natCast_atTop_atTop.eventually (exists_formula (β:=s.β₀) hc weights
      (lt_of_lt_of_le zero_lt_one (SpatialBell.width_exponents_lt_two s j j.isLt.le).1)
      (s.widths j j.isLt).1 s.slack (by norm_num : (0:ℝ) < 1000) weights_bound hA)
  filter_upwards [eventually_all.mpr single,eventually_ge_atTop 2] with N h hn
  have np : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  let amp := fun j : Fin s.k => (N:ℝ)^(s.widthExponent (j+1))
  have hp (j) : 0 < amp j := rpow_pos_of_pos np _
  let E := (N:ℝ)^(-A)
  have ep : 0 < E := rpow_pos_of_pos np _
  choose F hF hQ hD hB hE using fun (j : Fin s.k) => h j (N^3) (small _) (E/(32*amp j)) (by positivity [hp j])
  refine ⟨⟨F,hF,?_,hB,?_⟩⟩
  · intro j i t
    simpa only [s.degree j j.isLt] using hD j i t
  · intro j x shift hx hrow hy
    let y := (F j).argument shift x
    have row (i) : x i ∈ Icc (0:ℝ) (1000*(log N)^8*(N:ℝ)^(-s.widthExponent j)) := by
      refine ⟨(hx i).1,?_⟩
      simpa only [Packing.margin,Packing.width,← pow_mul] using hrow i
    have err := (F j).short_error x shift ep.le (fun i t => hB j i t _ (hx t))
      (fun i t => by rw [hF j]; exact hE j i t _ (row t))
    have q := hQ j y
    have b : |amp j*y| * (E/(32*amp j)) ≤ E := by
      rw [abs_mul,abs_of_pos (hp j)]
      calc _ ≤ (amp j*32)*(E/(32*amp j)) := by gcongr
           _ = _ := by field_simp [(hp j).ne']
    have id : y/Packing.width s N (j+1)=amp j*y := by
      simp [Packing.width,amp,rpow_neg np.le,div_eq_mul_inv,mul_comm]
    change |(F j).eval shift x-SpatialBell.value c s.β₀ (N^3) (y / Packing.width s N (j+1))| ≤ _
    rw [id]
    apply (abs_sub_le _ (∑ i, (F j).mass i*cos ((F j).freq i*y)) _).trans
    rw [abs_sub_comm (∑ i, _)]
    exact (add_le_add err (q.trans b)).trans_eq (by dsimp only [E]; ring)

theorem Table.growth {a c A : ℝ} {s : Scales a} {N : ℕ} (F : Table s c A N) (j : Fin s.k)
    (shift : ℝ) (x : Fin 5 → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hx : ∀ i, -b ≤ x i ∧ x i ≤ 8) :
    |(F.formula j).eval shift x| ≤ (2*exp (4*(N:ℝ)^s.dStar*sqrt b))^5 := by
  apply ((F.formula j).abs_eval x shift (fun _ => 2*exp (4*(N:ℝ)^s.dStar*sqrt b)) ?_).trans_eq (by simp)
  intro i t
  by_cases hpos : 0 ≤ x t
  · exact (F.bounded j i t _ ⟨hpos,(hx t).2⟩).trans (le_mul_of_one_le_right (by norm_num)
      (one_le_exp (by positivity [rpow_nonneg (Nat.cast_nonneg N) s.dStar])))
  · let p := (F.formula j).pol i t
    have hs := BPhysical.PhaseGrowth.negative (by norm_num : 0 < (8:ℝ)) (by norm_num : 0 ≤ (2:ℝ)) p
      (le_refl _) (F.bounded j i t) (b := -(x t)) (by linarith)
    rw [Complex.ofReal_neg,neg_neg] at hs
    apply hs.trans
    have sn : -(x t)/8 ≤ b := by linarith only [(hx t).1,hb]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (F.degree j i t) (by norm_num)) (sqrt_le_sqrt sn)
      (sqrt_nonneg _) (by positivity [rpow_nonneg (Nat.cast_nonneg N) s.dStar])

end PredictiveMemory.CubicExperiment.PhaseGate
