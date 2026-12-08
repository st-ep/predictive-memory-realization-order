import PredictiveMemory.CubicWireNormalization
import PredictiveMemory.BExperimentPhysicalScales
import PredictiveMemory.CubicPhysicalComparison

noncomputable section
open Real Filter Finset
namespace PredictiveMemory.CubicExperiment.Packing
open BPhysical PhaseGate Separated

/-- The root markers stay in the fixed interval used to construct the
return-test tables. The two separated expansions are fixed before the input. -/
theorem prepare_spatial {a c A : ℝ} (s : Scales a) (hc : 0 < c)
    (small : ∀ m, ∑ j ∈ range m,SpatialBell.radius c s.β₀ j ≤ 1/4) (accuracy : ℝ) (R : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (hn : 1 < (N:ℝ)) (hs : 0 < count (2/100) (margin N) (width s N) s.k)
      (F : Table s c A N),
      let D := designAt s (-1/100) (2/100) c accuracy R N hn hs
      (∀ l, |D.marker l 0| ≤ 1) ∧
      ∃ E : Fin _ → Bool → Expansion (Fin (2*s.k+1)),
        (∀ l v x,(E l v).value x=polynomialState F D l (if v then 5/100 else 4/100) x) ∧
        ∀ l v,(E l v).mass ≤ exp (spaceCost s.k*N) := by
  filter_upwards [designAt_lanes s c accuracy R,eventually_ge_atTop 2] with N settings n2 hn hs F
  intro D
  obtain ⟨w,_,_⟩ := settings hn hs
  let T := margin N
  have t1 : 1 ≤ T := w.margin
  have wh := mul_nonneg (zero_le_one.trans t1) (D.width_pos 0 (Nat.zero_le _)).le
  have mk (l) : |D.marker l 0| ≤ 1 := by
    let j : Fin s.k := ⟨0,s.depth_pos⟩
    let m : ↥(Calendar.markerSet D) := ⟨(0,D.marker l 0),Calendar.marker_mem D l j⟩
    have b : D.marker l 0 ∈ Calendar.band D T (.inl m) := by
      change _-5*T*D.width 0 ≤ _ ∧ _ ≤ _+7*T*D.width 0
      constructor <;> linarith only [wh]
    have h := w.geometry.bounds _ b
    change -1/100 ≤ D.marker l 0 ∧ D.marker l 0 ≤ -1/100+2/100 at h
    rw [abs_le]; constructor <;> linarith only [h.1,h.2]
  have root : D.width 0=(N:ℝ)⁻¹ := by
    change (N:ℝ)^(-s.widthExponent 0)=_
    rw [s.first_width,rpow_neg (zero_lt_one.trans hn).le,rpow_one]
  have vel : (N:ℝ)⁻¹ ≤ D.velocityWidth := by
    change _ ≤ T*D.width 0
    rw [← root]; exact le_mul_of_one_le_left (D.width_pos 0 (Nat.zero_le _)).le t1
  choose E eval mass using fun l (v : Bool) => separated_state (F:=F) D l (if v then 5/100 else 4/100)
    hc (small _) rfl (by omega) root vel
  exact ⟨mk,E,eval,mass⟩

/-- Any fixed Fourier exponent strictly below one can be obtained from
one of the compactly supported Gevrey masks. -/
theorem choose_gevrey {β : ℝ} (hb : β < 1) : ∃ p : ℕ, β ≤ (Gevrey.order p)⁻¹ := by
  obtain ⟨p,hp⟩ := exists_nat_gt ((1-β)⁻¹)
  have den : 0 < (2*(p:ℝ)+1) := by positivity
  have hβ : 0 < 1-β := sub_pos.mpr hb
  have hp' := (inv_lt_iff_one_lt_mul₀ hβ).mp hp
  refine ⟨p,?_⟩
  simp only [Gevrey.order,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  rw [show 1+(2*(p:ℝ)+1)⁻¹=(2*p+2)/(2*p+1) by field_simp; ring,inv_div]
  apply (le_div_iff₀ (by positivity : 0 < 2*(p:ℝ)+2)).mpr
  nlinarith only [hp',hb]

end PredictiveMemory.CubicExperiment.Packing
