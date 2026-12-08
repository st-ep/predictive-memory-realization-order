import PredictiveMemory.CubicPhysicalPreparation
import PredictiveMemory.BExperimentPhysicalIntegration
import PredictiveMemory.BExperimentBankExpansion

noncomputable section
open Real Filter Finset
namespace PredictiveMemory.CubicExperiment.Packing
open BPhysical PhaseGate Separated

/-- Actual cascades for the packed design, with all finite tables fixed before
any measurable input is supplied. The choice of the smoothing accuracy is
uniform over both the leaf set and the observation time. -/
theorem registers_of_return_bounds {a c B r h : ℝ} (s : Scales a) (hc : 0 < c)
    (small : ∀ m, ∑ j ∈ range m,SpatialBell.radius c s.β₀ j ≤ 1/4)
    {R : ℕ} (hR : 0 < R) (hB : 0 < B) (he : s.e < r) (hr : 0 < r) (hrh : r < h)
    (hβ : h < s.β₀) (hα : h < s.α) (hg : h < (1+s.γ)/2)
    (p : ℕ) (returns : ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, |x| ≤ 1 →
      ∃ T : ReturnRows.Table, ReturnBounds N r s.γ s.α x p T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (hn : 1 < (N:ℝ)) (hs : 0 < count (2/100) (margin N) (width s N) s.k),
      HasRegisterExpansion (designAt s (-1/100) (2/100) c 1 R N hn hs).score ((N:ℝ)^(-B)) (C*N*log N) := by
  let A := comparisonPower s.k B+2
  have hA : 0 < A := by dsimp [A,comparisonPower]; positivity
  obtain ⟨K,hK,poles⟩ := design_poles s (-1/100) (2/100) c 1 hR
  -- The normalization constant is chosen before N and its number of leaves.
  obtain ⟨C,hC,cost⟩ := physical_cost (s:=s.k) (q:=2*(s.k+1)) (U:=spaceCost s.k) (J:=stepCost s.k) hK
  refine ⟨C,hC,?_⟩
  have lg := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  filter_upwards [lg,poles,returns,tables_eventually s hc hA small,prepare_spatial (A:=A) s hc small 1 R,
    step_laws s.k,count_upper_eventually s,wireScore_approx_eventually s hc hB he hr hrh hβ hα hg 1 hR]
    with N hlog po re fs sep st countBound approx hn hs
  let D := designAt s (-1/100) (2/100) c 1 R N hn hs
  obtain ⟨P,hP⟩ := po hn hs
  obtain ⟨F⟩ := fs
  obtain ⟨marker,E,ev,mass⟩ := sep hn hs F
  choose T valid using fun l => re (D.marker l 0) (marker l)
  obtain ⟨j,v,Z,M,id⟩ := wire_expansion P T E st.1 st.2.1
  refine ⟨j,v,Z,1/8192,by norm_num,by norm_num,?_,?_⟩
  · rw [M]
    exact cost N hn.le hlog P T E st.1 countBound hP (fun l => (valid l).mass) mass st.2.2
  · intro u t; rw [id]; exact approx hn hs F p T E valid ev mass u t

end PredictiveMemory.CubicExperiment.Packing
