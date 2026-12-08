import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Simultaneous choices of the fixed exponents in Appendix I. -/
noncomputable section
open Filter
open scoped Topology
namespace PredictiveMemory.CubicExperiment

/-- Parameters at one fixed target exponent. The width formula used in the
proof makes the expression inside the maximum defining `dStar` constant. -/
structure Scales (target : ℝ) where
  k : ℕ
  e : ℝ
  γ : ℝ
  α : ℝ
  β : ℝ
  b₁ : ℝ
  b₂ : ℝ
  ρ : ℝ
  β₀ : ℝ
  dStar : ℝ
  widthExponent : ℕ → ℝ
  depth_pos : 0 < k
  span : 0 < γ ∧ 2*e-1 < γ ∧ γ < e ∧ e < α ∧ α < (1+γ)/2 ∧ e < 1
  fourier : 0 < β ∧ β < 1 ∧ α < β^2 ∧ α/β < b₁ ∧ b₁ < β*b₂ ∧ b₂ < 1
  first_width : widthExponent 0 = 1
  widths : ∀ j < k, widthExponent j < widthExponent (j+1) ∧
    widthExponent (j+1) < (1+e+widthExponent j)/2
  slack : 0 < ρ
  degree : ∀ j < k, widthExponent (j+1) - widthExponent j/2 + ρ = dStar
  degree_lt : dStar < (1+e)/2
  tails : max (max e dStar) (1/2) < β₀ ∧ β₀ < 1 ∧
    (dStar-1/2)*β₀/(β₀-1/2) < e
  exponent : target < 1 + widthExponent k

theorem exists_scales {target : ℝ} (ht : target < 3) : Nonempty (Scales target) := by
  let c := (max (target-2) (3/4) + 1)/2
  have hc : 3/4 < c ∧ c < 1 ∧ target < 2+c := by
    have h := max_lt (show target-2 < 1 by linarith) (by norm_num : (3/4:ℝ) < 1)
    dsimp [c]; constructor <;> [skip; constructor] <;>
      linarith [le_max_left (target-2) (3/4),le_max_right (target-2) (3/4)]
  let e := (1+c)/2
  let γ := (3*e-1)/2
  let α := (e + (1+γ)/2)/2
  have he : c < e ∧ e < 1 := by dsimp [e]; constructor <;> linarith [hc.2.1]
  have hspan : 0 < γ ∧ 2*e-1 < γ ∧ γ < e ∧ e < α ∧ α < (1+γ)/2 ∧ e < 1 := by
    dsimp [α,γ,e]; refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith [hc.1,hc.2.1]
  have hα : 0 < α ∧ α < 1 := by dsimp [α,γ,e]; constructor <;> linarith [hc.1,hc.2.1]
  let β := (α+3)/4
  have hβ : 0 < β ∧ β < 1 := by dsimp [β]; constructor <;> linarith [hα.1,hα.2]
  have hb : α < β^2 := by nlinarith only [sq_nonneg (β-1),hα.2,show 4*β = α+3 by dsimp [β]; ring]
  have hb' : α/β < β := (div_lt_iff₀ hβ.1).mpr (by nlinarith only [hb])
  let b₁ := (α/β+β)/2
  have hb₁ : α/β < b₁ ∧ b₁ < β := by dsimp [b₁]; constructor <;> linarith
  have hratio : b₁/β < 1 := (div_lt_one hβ.1).mpr hb₁.2
  let b₂ := (b₁/β+1)/2
  have hb₂ : b₁/β < b₂ ∧ b₂ < 1 := by dsimp [b₂]; constructor <;> linarith
  let ρ := (e-c)/4
  let d := (1+c)/2 + ρ
  have hρ : 0 < ρ := by dsimp [ρ]; linarith [he.1]
  have hd : d < (1+e)/2 := by dsimp [d,ρ]; linarith [he.1]
  have hd₁ : d < 1 := by linarith [he.2]
  have hden : 0 < e-d+1/2 := by linarith [hd,hc.1,he.1]
  let z := (e/2)/(e-d+1/2)
  have hz : z < 1 := (div_lt_one hden).mpr (by linarith [hd])
  let b := max (max e d) (1/2)
  have hbl : b < 1 := max_lt (max_lt he.2 hd₁) (by norm_num)
  let β₀ := (max b z + 1)/2
  have hm := max_lt hbl hz
  have hb₀ : b < β₀ ∧ z < β₀ ∧ β₀ < 1 := by
    dsimp [β₀]; refine ⟨?_,?_,?_⟩ <;> linarith [le_max_left b z,le_max_right b z]
  have hpen : (d-1/2)*β₀/(β₀-1/2) < e := by
    apply (div_lt_iff₀ (by linarith [le_max_right (max e d) (1/2),hb₀.1] : 0 < β₀-1/2)).mpr
    have h := (div_lt_iff₀ hden).mp hb₀.2.1
    linarith only [h]
  let a (j : ℕ) := 1 + c*(1-(1/2:ℝ)^j)
  have hlim : Tendsto (fun j : ℕ => c*(1/2:ℝ)^j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).const_mul c
  obtain ⟨k, hk, hk'⟩ := ((eventually_ge_atTop 1).and
    (hlim.eventually (gt_mem_nhds (by linarith [hc.2.2] : 0 < 2+c-target)))).exists
  refine ⟨{ k := k, e := e, γ := γ, α := α, β := β, b₁ := b₁, b₂ := b₂, ρ := ρ,
            β₀ := β₀, dStar := d, widthExponent := a, depth_pos := hk, span := hspan,
            fourier := ⟨hβ.1,hβ.2,hb,hb₁.1,by linarith only [(div_lt_iff₀ hβ.1).mp hb₂.1],hb₂.2⟩,
            first_width := by simp [a], slack := hρ, degree_lt := hd, tails := ⟨hb₀.1,hb₀.2.2,hpen⟩,
            widths := ?_, degree := ?_, exponent := ?_ }⟩
  · intro j _
    dsimp [a]; rw [pow_succ]
    have hpos : 0 < c*(1/2:ℝ)^j := mul_pos (by linarith [hc.1]) (by positivity)
    constructor <;> linarith only [hpos,he.1]
  · intro j _; dsimp [a,d]; rw [pow_succ]; ring
  · dsimp [a] at *; linarith only [hk']

end PredictiveMemory.CubicExperiment
