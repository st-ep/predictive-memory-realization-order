import PredictiveMemory.BExperimentBankPulseBounds

/-! Physical marker and payload pulses have disjoint chart supports. Their
expanded spatial bands stay inside the root interval, including compensators. -/
noncomputable section
open Real Set
namespace PredictiveMemory.CubicExperiment.Calendar

variable {k S : ℕ}

abbrev Patch (D : ScoreDesign k S) := Sum ↥(markerSet D) (Fin S)

def band (D : ScoreDesign k S) (T : ℝ) : Patch D → Set ℝ
  | .inl m => Icc (m.val.2-5*T*D.width m.val.1) (m.val.2+7*T*D.width m.val.1)
  | .inr l => Icc (D.daughter l k-2*T*D.width k) (D.daughter l k+5*T*D.width k)

structure PatchGeometry (D : ScoreDesign k S) (T lo root : ℝ) : Prop where
  disjoint : ∀ (p q : Patch D) {x}, x ∈ band D T p → x ∈ band D T q → p=q
  bounds : ∀ p, band D T p ⊆ Icc lo (lo+root)
  bridge : ∀ (l : Fin S) (j : Fin k) {x}, x ∈ Icc (D.bridge l j-2*T*D.width j) (D.bridge l j+2*T*D.width j) →
    x ∈ Icc lo (lo+root) ∧ ∀ p, x ∉ band D T p

theorem marker_witness (D : ScoreDesign k S) (m : ↥(markerSet D)) :
    ∃ l : Fin S, ∃ j : Fin k, m.val = (j.val,D.marker l j) := by
  classical
  obtain ⟨⟨l,j⟩,_,h⟩ := Finset.mem_image.mp m.property
  exact ⟨l,j,h.symm⟩

/-- Chart support of the terminal payload, translated back to its own cycle.
The second compensation ends below the upper endpoint of the band. -/
theorem leaf_clock {T w lane m t : ℝ} (hT : 1 ≤ T) (hw : 0 < w) (hl : 0 < lane)
    (ht : let h := w/(2*lane); let a := crossing lane m-h/2; let d := (7/4:ℝ)*T*h;
      t ∈ Icc a (a+2*d+h)) :
    chart lane t ∈ Icc (m-2*T*w) (m+5*T*w) := by
  obtain ⟨ha,hb⟩ := ht
  have hd := chart_difference hl m t
  have he : 2*lane*(w/(2*lane))=w := by field_simp
  have he' : 2*lane*(T*(w/(2*lane)))=T*w := by field_simp
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left ha hl.le,mul_le_mul_of_nonneg_left hb hl.le,
    mul_nonneg (sub_nonneg.mpr hT) hw.le]

end PredictiveMemory.CubicExperiment.Calendar

namespace PredictiveMemory.CubicExperiment.Packing
open Calendar

variable {lo root T : ℝ} {w : ℕ → ℝ} {k : ℕ} (hT : 1 ≤ T) (hw : ∀ j, 0 < w j)
  (hk : 0 < k) (hS : 0 < count root T w k) (B E H κ : ℝ → ℝ)
  (hB : Continuous B) (hE : Continuous E) (hH : Continuous H) (hκ : Continuous κ)

private theorem levelBand_root {k j : ℕ} (hT : 1 ≤ T) (hw : ∀ j, 0 < w j)
    (l : Fin (count root T w k)) (hj : j ≤ k) (s : Site) :
    levelBand lo root T w k l j s ⊆ Icc lo (lo+root) := by
  let p := route root T w k l
  have hT₀ : 0 < T := by linarith
  intro x hx
  have hit := siteBand_subset hT₀ (hw j) (p j) s hx
  have hn := allocation_inside (lo:=lower lo T w p j) hT₀ (hw j) (⟨p j,route_lt root T w k l hj⟩ : Fin _)
  exact branch_nested hT hw k l (Nat.zero_le j) hj (hn hit)

/-- The abstract geometry of this bank is supplied by its actual finite tree,
including equality of shared marker centers in the deduplicated marker set. -/
theorem patch_geometry :
    PatchGeometry (design lo root T w hw k hk hS (by linarith) B E H κ hB hE hH hκ) T lo root := by
  let D := design lo root T w hw k hk hS (by linarith) B E H κ hB hE hH hκ
  have mark {l : Fin _} {j : Fin k} {m : ↥(markerSet D)} (hm : m.val=(j.val,D.marker l j)) :
      band D T (.inl m)=levelBand lo root T w k l j .marker := by
    change Icc (m.val.2-5*T*w m.val.1) (m.val.2+7*T*w m.val.1)=_
    rw [hm]; rfl
  have leaf (l : Fin _) : band D T (.inr l)=levelBand lo root T w k l k .leaf := rfl
  constructor
  · intro p q x hp hq
    cases p with
    | inl m =>
      obtain ⟨l,j,hm⟩ := marker_witness D m
      rw [mark hm] at hp
      cases q with
      | inl m' =>
        obtain ⟨l',j',hm'⟩ := marker_witness D m'
        rw [mark hm'] at hq
        obtain ⟨he,_,hr,_⟩ := unique_site hT hw l l' .marker .marker j.isLt.le j'.isLt.le j.isLt j'.isLt hp hq
        have hfin : j=j' := Fin.ext he
        subst j'
        apply congrArg Sum.inl
        apply Subtype.ext
        rw [hm,hm']
        congr 1
        change marker (lower lo T w _ _) T _ _=marker (lower lo T w _ _) T _ _
        rw [lower_congr lo T w _ _ j (fun n hn => hr n hn.le),hr j le_rfl]
      | inr l' =>
        rw [leaf l'] at hq
        have he := (unique_site hT hw l l' .marker .leaf j.isLt.le le_rfl j.isLt rfl hp hq).2.1
        cases he
    | inr l =>
      rw [leaf l] at hp
      cases q with
      | inr l' =>
        rw [leaf l'] at hq
        exact congrArg Sum.inr ((unique_site hT hw l l' .leaf .leaf le_rfl le_rfl rfl rfl hp hq).2.2.2 rfl)
      | inl m =>
        obtain ⟨l',j,hm⟩ := marker_witness D m
        rw [mark hm] at hq
        have he := (unique_site hT hw l l' .leaf .marker le_rfl j.isLt.le rfl j.isLt hp hq).2.1
        cases he
  · rintro (m|l)
    · obtain ⟨l,j,hm⟩ := marker_witness D m
      rw [mark hm]
      exact levelBand_root hT hw l j.isLt.le .marker
    · rw [leaf l]
      exact levelBand_root hT hw l le_rfl .leaf
  · intro l j x hx
    change x ∈ levelBand lo root T w k l j .bridge at hx
    refine ⟨levelBand_root hT hw l j.isLt.le .bridge hx,?_⟩
    rintro (m|l') hp
    · obtain ⟨l',j',hm⟩ := marker_witness D m
      rw [mark hm] at hp
      have he := (unique_site hT hw l l' .bridge .marker j.isLt.le j'.isLt.le j.isLt j'.isLt hx hp).2.1
      cases he
    · rw [leaf l'] at hp
      have he := (unique_site hT hw l l' .bridge .leaf j.isLt.le le_rfl j.isLt rfl hx hp).2.1
      cases he

end PredictiveMemory.CubicExperiment.Packing
