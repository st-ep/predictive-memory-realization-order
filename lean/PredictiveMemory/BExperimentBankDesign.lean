import PredictiveMemory.BExperimentBankAdmissible
import PredictiveMemory.CubicDesignAtScale

/-! The concrete unified score design and both physical lanes satisfy every
fixed-clock calibration estimate at all sufficiently large integer scales. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace PredictiveMemory.CubicExperiment.Packing
open Calendar

theorem designAt_lanes {a : ℝ} (s : Scales a) (c accuracy : ℝ) (R : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (hN : 1 < (N:ℝ)) (hS : 0 < count (2/100) (margin N) (width s N) s.k),
      let D := designAt s (-1/100) (2/100) c accuracy R N hN hS
      LaneSettings D (margin N) (-1/100) (2/100) (4/100) ∧
      LaneSettings D (margin N) (-1/100) (2/100) (5/100) ∧
      ∀ l, ScoreDesign.TreeGeometry D l (margin N) := by
  have site (lane : ℝ) (hl : 1/100 < lane) : Icc (-1/100:ℝ) ((-1/100)+(2/100)) ⊆ Ioo (-lane) lane :=
    fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hw := lane_settings_eventually s (by norm_num : (0:ℝ)<4/100) (by norm_num) (site _ (by norm_num))
  have hr := lane_settings_eventually s (by norm_num : (0:ℝ)<5/100) (by norm_num) (site _ (by norm_num))
  have hlog := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  filter_upwards [hw,hr,hlog,eventually_ge_atTop 1] with N hwrite hread hlarge h₁ hN hS
  have hmargin : 1 ≤ margin N := one_le_pow₀ hlarge
  have hh (j : ℕ) : 0 < width s N j := rpow_pos_of_pos (by linarith) _
  let D := designAt s (-1/100) (2/100) c accuracy R N hN hS
  have hg : PatchGeometry D (margin N) (-1/100) (2/100) := patch_geometry hmargin hh s.depth_pos hS _ _ _ _ _ _ _ _
  exact ⟨hwrite D hg rfl rfl,hread D hg rfl rfl,
    fun l => tree_geometry hmargin hh s.depth_pos hS (fun _ _ h h' => scaled_widths_mono s h₁ h h') _ _ _ _ _ _ _ _ l⟩

end PredictiveMemory.CubicExperiment.Packing
