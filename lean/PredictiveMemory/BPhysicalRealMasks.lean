import PredictiveMemory.BPhysicalMaskSpectrum

/-! Real sine and cosine expansions and finite frequency truncation of the four
actual masks. The cutoff and its coefficients are chosen before the input. -/
noncomputable section
open Set Real Finset
namespace PredictiveMemory.BPhysical.MaskSpectrum
open Gevrey RootDetector

abbrev Mode := (ℤ×ℤ)×Bool
def frequency (m : Mode) := totalFreq m.1
def angle (k : ℤ×ℤ) (s v : ℝ) := 2*π*((k.1:ℝ)*coord s+(k.2:ℝ)*coord v)
def scalarWave (m : Mode) (s v : ℝ) := if m.2 then sin (angle m.1 s v) else cos (angle m.1 s v)
def scalarCoeff (p : ℕ) (root : ℝ) (k : Kind) (m : Mode) :=
  if m.2 then -(coefficients p root k m.1).im else (coefficients p root k m.1).re

theorem scalarWave_bound (m : Mode) (s v : ℝ) : |scalarWave m s v| ≤ 1 := by
  unfold scalarWave
  split <;> first | exact abs_sin_le_one _ | exact abs_cos_le_one _

def modes (B : ℕ) : Finset Mode := by
  classical
  let J := Finset.Icc (-(B:ℤ)) B
  exact ((J.product J).product (Finset.univ : Finset Bool)).filter (fun m => frequency m ≤ B)

theorem in_modes {m : Mode} {B : ℕ} : m ∈ modes B ↔ frequency m ≤ B := by
  classical
  unfold modes
  rw [mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have aux (z : ℤ) (h : z.natAbs ≤ B) : z ∈ Finset.Icc (-(B:ℤ)) B := by
    rw [Finset.mem_Icc,← abs_le,← Int.natCast_natAbs]; exact_mod_cast h
  change m.1.1.natAbs+m.1.2.natAbs ≤ B at h
  exact mem_product.mpr ⟨mem_product.mpr ⟨aux _ (by omega),aux _ (by omega)⟩,mem_univ _⟩

private theorem wave_product (i : ℤ×ℤ) (s v : ℝ) :
    wave i.1 (coord s)*wave i.2 (coord v) = Complex.exp ((angle i s v:ℂ)*Complex.I) := by
  rw [wave_formula,wave_formula,←Complex.exp_add]
  congr 1; unfold angle; push_cast; ring

/-- Coefficients and their tail majorant are simultaneous for all four masks. -/
theorem real_masks (p : ℕ) (R : ℝ) : ∃ c : ℝ, 0 < c ∧ ∃ M ≥ (1:ℝ), ∀ root, |root| ≤ R → ∀ k,
    Summable (fun m : Mode => |scalarCoeff p root k m| *exp (c*(frequency m:ℝ)^(order p)⁻¹)) ∧
    (∑' m, |scalarCoeff p root k m| *exp (c*(frequency m:ℝ)^(order p)⁻¹)) ≤ M ∧
    ∀ s ∈ Icc (-2:ℝ) 2, ∀ v ∈ Icc (-2:ℝ) 2,
      HasSum (fun m : Mode => scalarCoeff p root k m * scalarWave m s v) (atom p root k s v) := by
  classical
  obtain ⟨c,hc,M,h⟩ := masks p R
  refine ⟨c,hc,max 1 (2*M),le_max_left ..,?_⟩
  intro root hr k
  obtain ⟨hs,hb,he⟩ := h root hr k
  let mass := fun i : ℤ×ℤ => ‖coefficients p root k i‖*exp (c*(totalFreq i:ℝ)^(order p)⁻¹)
  have pos (i) : 0 ≤ mass i := mul_nonneg (norm_nonneg _) (exp_pos _).le
  have sc : Summable (fun m : Mode => mass m.1) := by
    simpa using (hs.mul_of_nonneg (hasSum_fintype (fun _ : Bool => (1:ℝ))).summable pos (fun _ => zero_le_one))
  have cb (m : Mode) : |scalarCoeff p root k m| ≤ ‖coefficients p root k m.1‖ := by
    unfold scalarCoeff
    split
    · rw [abs_neg]; exact Complex.abs_im_le_norm _
    · exact Complex.abs_re_le_norm _
  let w := fun m : Mode => |scalarCoeff p root k m| *exp (c*(frequency m:ℝ)^(order p)⁻¹)
  have hbound (m : Mode) : w m ≤ mass m.1 := mul_le_mul_of_nonneg_right (cb m) (exp_pos _).le
  have sw : Summable w := sc.of_nonneg_of_le (fun m => mul_nonneg (abs_nonneg _) (exp_pos _).le) hbound
  have sm : (∑' m : Mode, mass m.1) = 2*∑' i, mass i := by
    rw [sc.tsum_prod]; simp [tsum_fintype,←two_mul,tsum_mul_left]
  refine ⟨sw,(sw.tsum_le_tsum hbound sc).trans (sm.le.trans ((mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ)≤2)).trans (le_max_right ..))),?_⟩
  intro s hs' v hv
  let F := fun m : Mode => scalarCoeff p root k m*scalarWave m s v
  have sf : Summable F := sw.of_norm_bounded (fun m => by
    rw [Real.norm_eq_abs,abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) (scalarWave_bound m s v)).trans
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_exp (mul_nonneg hc.le (rpow_nonneg (Nat.cast_nonneg _) _))))
  have hh := Complex.reCLM.hasSum (he s hs' v hv)
  have eq (i : ℤ×ℤ) :
      ((coefficients p root k i*wave i.1 (coord s)*wave i.2 (coord v))).re = ∑ b : Bool, F (i,b) := by
    rw [mul_assoc,wave_product,Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Fintype.sum_bool]
    dsimp [F,scalarCoeff,scalarWave]
    ring
  have ht : (∑' m, F m) = atom p root k s v := by
    rw [sf.tsum_prod]
    simp_rw [tsum_fintype,←eq]
    exact hh.tsum_eq
  change HasSum F _
  rw [←ht]; exact sf.hasSum

set_option maxHeartbeats 400000 in
/-- Truncating at total frequency B loses at most one copy of the tail
budget per factor, uniformly on real arguments. -/
theorem truncation {f : Mode → ℝ} {c β M u : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β)
    (hs : Summable (fun m => |f m| *exp (c*(frequency m:ℝ)^β)))
    (hm : (∑' m, |f m| *exp (c*(frequency m:ℝ)^β)) ≤ M)
    {g : Mode → ℝ} (hg : ∀ m, |g m| ≤ 1) (he : HasSum (fun m => f m*g m) u) (B : ℕ) :
    |u-∑ m ∈ modes B, f m*g m| ≤ exp (-c*(B:ℝ)^β)*M := by
  classical
  let z := exp (-c*(B:ℝ)^β)
  have htail (m : Mode) (hh : m ∉ modes B) : |f m*g m| ≤ z*(|f m| *exp (c*(frequency m:ℝ)^β)) := by
    have hB := lt_of_not_ge (mt in_modes.mpr hh)
    have hpow := rpow_le_rpow (by positivity : 0 ≤ (B:ℝ)) (by exact_mod_cast hB.le : (B:ℝ) ≤ (frequency m:ℝ)) hβ
    have hex : 1 ≤ z*exp (c*(frequency m:ℝ)^β) := by
      dsimp [z]; rw [←exp_add]
      exact one_le_exp (by linarith [mul_le_mul_of_nonneg_left hpow hc])
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg m)).trans ((le_mul_of_one_le_right (abs_nonneg _) hex).trans_eq (by ring))
  let T := {m : Mode | m ∉ modes B}
  let w := fun m : Mode => |f m| * exp (c*(frequency m:ℝ)^β)
  let v := fun m : T => f m.val*g m.val
  have hv : Summable v := he.summable.subtype T
  have hw : Summable (fun m : Mode => z*w m) := hs.mul_left z
  have hpos (m : Mode) : 0 ≤ z*w m := mul_nonneg (exp_pos _).le (mul_nonneg (abs_nonneg _) (exp_pos _).le)
  have hdiff := (he.summable.sum_add_tsum_subtype_compl (modes B)).trans he.tsum_eq
  have heq : u - ∑ m ∈ modes B, f m*g m = ∑' m : T, v m := by
    change u - ∑ m ∈ modes B, f m*g m = ∑' m : {m // m ∉ modes B}, f m.val*g m.val
    linarith only [hdiff]
  rw [heq,←Real.norm_eq_abs]
  calc
    _ ≤ ∑' m : T, ‖v m‖ := norm_tsum_le_tsum_norm hv.norm
    _ ≤ ∑' m : T, z*w m.val := by
      apply Summable.tsum_le_tsum (hf:=hv.norm) (hg:=hw.subtype T)
      intro m; exact htail m.val m.property
    _ ≤ ∑' m : Mode, z*w m := Summable.tsum_subtype_le _ T hpos hw
    _ = z*∑' m : Mode, w m := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (exp_pos _).le

end PredictiveMemory.BPhysical.MaskSpectrum
