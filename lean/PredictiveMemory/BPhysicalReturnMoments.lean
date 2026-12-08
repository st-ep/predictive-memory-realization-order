import PredictiveMemory.BPhysicalCrossingLabel
import PredictiveMemory.BExperimentReturn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Changing variables on every complete traversal turns the physical-time
moments exactly into finite power sums. No condition on the input between the
counted visits is needed. -/
noncomputable section
open Set MeasureTheory Real Finset Function
namespace PredictiveMemory.BPhysical.ReturnGeometry.Detector
open CubicExperiment
variable {u : Input 1} {a b L R c : ℝ} (D : Detector L R c)

def moment (u : Input 1) (h V : ℝ → ℝ) (a b : ℝ) (p : ℕ) : ℝ :=
  ∫ t in a..b, (2*velocity u t*h (position u t))*V (velocity u t)*(D.value u t)^p

theorem crossing_moments (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 < c)
    (hla : position u a ≤ L) (hlb : position u b ≤ L)
    {δ : ℝ} (hδ : 0 < δ) (hscale : 2*δ ≤ c) (hw : R-L ≤ 2*c*δ)
    {h V : ℝ → ℝ} (hh : Continuous h) (hs : ∀ x, x ∉ Ioo L R → h x = 0)
    (hm : (∫ s in L..R, h s) = 1) (hV₀ : ∀ v, v ≤ 2*c → V v = 0)
    (hV₁ : ∀ v, 4*c ≤ v → V v = 1) {p : ℕ} (hp : 0 < p) :
    D.moment u h V a b p = @Finset.sum (Crossing u a b L R c) ℝ _ (Crossing.fintype ha hc).elems
      (fun C => (D.value u C.entry)^p) := by
  classical
  letI : Fintype (Crossing u a b L R c) := Crossing.fintype ha hc
  let base := fun t => 2*velocity u t*h (position u t)
  let part := fun C : Crossing u a b L R c => (Ioc C.entry C.exitTime).indicator (fun t => base t*(D.value u C.entry)^p)
  let kind := fun t => base t*V (velocity u t)*(D.value u t)^p
  have poscont : Continuous (position u) := continuous_iff_continuousAt.mpr fun t => (position_hasDerivAt u t).continuousAt
  have velcont := velocity_continuous u
  have baseCont : Continuous base := by dsimp [base]; fun_prop
  have part_int (C : Crossing u a b L R c) : IntervalIntegrable (part C) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact ((baseCont.mul continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator measurableSet_Ioc
  have eqt (t : ℝ) (ht : t ∈ Icc a b) : kind t = ∑ C : Crossing u a b L R c, part C t := by
    by_cases hC : ∃ C : Crossing u a b L R c, t ∈ Ioc C.entry C.exitTime
    · obtain ⟨C,htC⟩ := hC
      rw [sum_eq_single C]
      · have hpart : part C t = base t*(D.value u C.entry)^p := indicator_of_mem htC _
        have hmem := Ioc_subset_Icc_self htC
        dsimp only [kind]
        rw [hpart,D.constantOn C ha hc hmem]
        by_cases hy : D.value u C.entry = 0
        · simp [hy,zero_pow hp.ne']
        · rw [hV₁ _ (D.positive_speed C ha hc hy hmem),mul_one]
      · intro C' _ hne
        exact indicator_of_notMem (fun ht' => (Set.disjoint_left.mp (Crossing.disjoint hc hne))
          (Ioc_subset_Icc_self ht') (Ioc_subset_Icc_self htC)) _
      · simp
    · have hzero (C : Crossing u a b L R c) : part C t = 0 :=
        indicator_of_notMem (fun ht' => hC ⟨C,ht'⟩) _
      simp only [hzero,Finset.sum_const_zero]
      dsimp [kind,base]
      by_cases hi : position u t ∈ Ioo L R
      · by_cases hv : velocity u t ≤ 2*c
        · simp [hV₀ _ hv]
        · obtain ⟨C,hC'⟩ := crossing_of_event u ha ht hi hla hlb hc hδ hw (by linarith)
          have hne : C.entry ≠ t := fun he => hi.1.ne (C.left.symm.trans (congrArg (position u) he))
          exact (hC ⟨C,lt_of_le_of_ne hC'.1 hne,hC'.2⟩).elim
      · simp [hs _ hi]
  have onePass (C : Crossing u a b L R c) : (∫ t in C.entry..C.exitTime, base t) = 1 := by
    have he := intervalIntegral.integral_comp_mul_deriv (a:=C.entry) (b:=C.exitTime)
      (fun t _ => position_hasDerivAt u t)
      (show Continuous (fun q => 2*velocity u q) from continuous_const.mul velcont).continuousOn hh
    simpa [base,Function.comp_def,mul_comm,C.left,C.right,hm] using he
  have massPart (C : Crossing u a b L R c) : (∫ t in a..b, part C t) = (D.value u C.entry)^p := by
    rw [intervalIntegral.integral_of_le hab]
    change (∫ t in Ioc a b, (Ioc C.entry C.exitTime).indicator _ t) = _
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc C.first C.last),
      ← intervalIntegral.integral_of_le C.ordered.le,intervalIntegral.integral_mul_const,onePass,one_mul]
  change (∫ t in a..b, kind t) = ∑ C : Crossing u a b L R c, (D.value u C.entry)^p
  calc
    _ = ∫ t in a..b, ∑ C : Crossing u a b L R c, part C t := by
      apply intervalIntegral.integral_congr
      intro t ht; exact eqt t (by simpa only [uIcc_of_le hab] using ht)
    _ = _ := by rw [intervalIntegral.integral_finset_sum (fun C _ => part_int C)]; simp_rw [massPart]

end PredictiveMemory.BPhysical.ReturnGeometry.Detector
