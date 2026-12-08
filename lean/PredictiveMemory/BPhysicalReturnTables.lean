import PredictiveMemory.BPhysicalMixture
import PredictiveMemory.BPhysicalAttenuationRule
import PredictiveMemory.BPhysicalBandError
import PredictiveMemory.BPhysicalSampledWord

/-! The finite-scale return table on two genuine spans, with explicit error
charges for the outer Fourier cutoff, common pole sampling, finite filter
cutoff, common attenuation sampling and signed exponential sampling. -/
noncomputable section
open Real Finset Set
namespace PredictiveMemory.BPhysical.ReturnRows
open CubicExperiment MaskSpectrum ReturnWords ReturnBudget BandForcing RootDetector

private theorem real_error {z : ℂ} {r E : ℝ} (h : ‖z-r‖ ≤ E) : |z.re-r| ≤ E := by
  have := (Complex.abs_re_le_norm (z-r)).trans h; simpa using this

private theorem pole_table {p K : ℕ} {R x D l : ℝ} (A : Budget p R) (hx : |x| ≤ R)
    (i : Indices) (hv : i.Valid D) (W : Word K i.outer) (hl : l ∈ Set.Icc 1 2) :
    ∃ P : Table, P.mass ≤ i.bandMass A.M*i.signedMass K ∧
      ∀ u (a b : Bool → ℝ), (∀ j, 0 ≤ a j) → (∀ j, a j ≤ b j) → (∀ j, b j-a j ≤ D) →
        |P.eval u a b-(RateWords.analyticWord W p x u a b l).re| ≤ i.sourceError K A.M A.c (Gevrey.order p)⁻¹ D+
          i.bandError K A.M A.c (Gevrey.order p)⁻¹ D+i.bandMass A.M*i.signedError K := by
  classical
  let J := Fin (i.attenuationDegree+1)
  let w := fun j : J => zWeight i A.M j
  let z := fun j : J => zNode i A.M j
  have hwidth := attenuation_bounds A.M_ge
  have hn (j : J) : |z j| ≤ aperture A.M := (node_cap hv A.M_ge (mem_range.mpr j.isLt)).trans hwidth.2.1
  choose P hm he using fun j : J => signed_rows A hx W i.inner hl (hn j) hv.signed_pos
  have hw : (∑ j,|w j|) ≤ i.bandMass A.M := by
    rw [Fin.sum_univ_eq_sum_range (fun j => |zWeight i A.M j|)]; exact zMass hv A.M_ge
  have hP : 0 ≤ i.signedMass K := by unfold Indices.signedMass; positivity
  refine ⟨mix w P,mass_mix_le w P hw hP hm,?_⟩
  intro u a b ha hb hd
  let B := fun j : J => bandWord W p x i.inner l u a b (z j)
  let B₁ := bandWord W p x i.inner l u a b 1
  have hsq (j) : (b j-a j)^2 ≤ (i.signedDegree:ℝ) :=
    (pow_le_pow_left₀ (sub_nonneg.mpr (hb j)) (hd j) 2).trans hv.signed_span
  have e₁ := sum_error w (fun j => (P j).eval u a b) B hw (by unfold Indices.signedError; positivity : 0 ≤ i.signedError K)
    (fun j => he j u a b ha hb hsq)
  have e₂ : |(∑ j,w j*B j)-B₁| ≤ i.bandError K A.M A.c (Gevrey.order p)⁻¹ D := by
    rw [Fin.sum_univ_eq_sum_range (fun j => zWeight i A.M j*bandWord W p x i.inner l u a b (zNode i A.M j))]; exact attenuation_word A hx W hv (zero_le_one.trans hl.1) u a b hb hd
  have e₃ := real_error (source_error A hx W i.inner (zero_lt_one.trans_le hl.1) hv.span u a b hb hd)
  rw [mix_eval]
  have t₁ := abs_sub_le (∑ j,w j*(P j).eval u a b) (∑ j,w j*B j) B₁
  have t₂ := abs_sub_le (∑ j,w j*(P j).eval u a b) B₁ (RateWords.analyticWord W p x u a b l).re
  rw [abs_sub_comm] at e₃
  change |B₁-(RateWords.analyticWord W p x u a b l).re| ≤ i.sourceError K A.M A.c (Gevrey.order p)⁻¹ D at e₃
  linarith only [e₁,e₂,e₃,t₁,t₂]

private theorem one_word {p K : ℕ} {R x D : ℝ} (A : Budget p R) (hx : |x| ≤ R)
    (i : Indices) (hv : i.Valid D) (W : Word K i.outer) :
    ∃ P : Table, P.mass ≤ i.rateMass K D*(i.bandMass A.M*i.signedMass K) ∧
      ∀ u (a b : Bool → ℝ), (∀ j, 0 ≤ a j) → (∀ j, a j ≤ b j) → (∀ j, b j-a j ≤ D) →
        |P.eval u a b-W.eval p x u a b| ≤ i.rateError K D+i.rateMass K D*(i.sourceError K A.M A.c (Gevrey.order p)⁻¹ D+
          i.bandError K A.M A.c (Gevrey.order p)⁻¹ D+i.bandMass A.M*i.signedError K) := by
  classical
  have hp := pole_width_bounds
  obtain ⟨d,w,pole,hpoles,hw₀,rateApprox⟩ := RateWords.rate_rule (K:=K) (B:=i.outer) hv.span radius_bounds.1
    radius_bounds.2 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hv.accuracy i.rateDegree
  let J := Fin (d+1)
  let v := fun j : J => w j
  have hw : (∑ j, |v j|) ≤ i.rateMass K D := by rw [Fin.sum_univ_eq_sum_range (fun j => |w j|)]; exact hw₀
  choose P hm he using fun j : J => pole_table A hx i hv W (hpoles j (mem_range.mpr j.isLt))
  have hmpos (j : J) : 0 ≤ (P j).mass := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨mix v P,mass_mix_le v P hw ((hmpos 0).trans (hm 0)) hm,?_⟩
  intro u a b ha hb hd
  let ref := fun j : J => (RateWords.analyticWord W p x u a b (pole j)).re
  let E := i.sourceError K A.M A.c (Gevrey.order p)⁻¹ D+i.bandError K A.M A.c (Gevrey.order p)⁻¹ D+i.bandMass A.M*i.signedError K
  have hE : 0 ≤ E := (abs_nonneg _).trans (he 0 u a b ha hb hd)
  have app := sum_error v (fun j => (P j).eval u a b) ref hw hE (fun j => he j u a b ha hb hd)
  have target : |(∑ j,v j*ref j)-W.eval p x u a b| ≤ i.rateError K D := by
    have h := real_error (rateApprox W p x u a b ha hb hd)
    rw [Fin.sum_univ_eq_sum_range (fun j => w j*(RateWords.analyticWord W p x u a b (pole j)).re)]; simpa [Complex.mul_re] using h
  rw [mix_eval]
  apply (abs_sub_le _ (∑ j,v j*ref j) _).trans
  linarith only [app,target]

/-- One signed table, fixed before either history, works on both spans
for every measurable input. The source filters run through the full gap. -/
theorem finite_table {p : ℕ} {R x : ℝ} (A : Budget p R) (hx : |x| ≤ R)
    (i : Indices) (T D : ℝ) (hv : i.Valid D) :
    let K := capacity T
    ∃ P : Table, P.mass ≤ i.totalMass K A.M D ∧
      ∀ u (a b : Bool → ℝ), (∀ j, 0 ≤ a j) → (∀ j, a j ≤ b j) → (∀ j, b j-a j ≤ D) →
        |P.eval u a b-test p x T u (a false) (b false)*test p x T u (a true) (b true)| ≤
          i.totalError K A.M A.c (Gevrey.order p)⁻¹ D := by
  classical
  let K := capacity T
  let F := batch p x K i.outer
  have hw : (∑ j, |F.w j|) ≤ Indices.maskMass K A.M := batch_mass A hx K i.outer
  choose P hm he using fun j : F.Terms => one_word A hx i hv (F.term j)
  let V := mix F.w P
  have hp₁ : 0 ≤ i.rateMass K D := (exp_pos _).le
  have hp₂ : 0 ≤ i.bandMass A.M := by unfold Indices.bandMass base; have h := (attenuation_bounds A.M_ge).1; positivity
  have hp₃ : 0 ≤ i.signedMass K := by unfold Indices.signedMass; positivity
  have mass := mass_mix_le F.w P hw (mul_nonneg hp₁ (mul_nonneg hp₂ hp₃)) hm
  refine ⟨V,mass.trans_eq (by unfold Indices.totalMass; ring),?_⟩
  intro u a b ha hb hd
  have eF := batch_error A hx T i.outer u a b hv.span ha hb hd
  let E := i.rateError K D+i.rateMass K D*(i.sourceError K A.M A.c (Gevrey.order p)⁻¹ D+
    i.bandError K A.M A.c (Gevrey.order p)⁻¹ D+i.bandMass A.M*i.signedError K)
  have mpos := zero_le_one.trans A.M_ge
  have dp := zero_le_one.trans hv.span
  have epos : 0 ≤ E := by
    have rz := ratio_mem
    have hp : 0 ≤ i.rateNorm K D := mul_nonneg (pow_nonneg dp _) (exp_pos _).le
    have hz := (attenuation_bounds A.M_ge).1
    dsimp only [E,Indices.rateError,Indices.sourceError,Indices.bandError,Indices.signedError,Indices.bandNorm]
    positivity [sub_pos.mpr rz.2,rz.1]
  have e := sum_error F.w (fun j => (P j).eval u a b) (fun j => (F.term j).eval p x u a b) hw epos
    (fun j => he j u a b ha hb hd)
  change |(mix F.w P).eval u a b-_| ≤ _
  rw [mix_eval]
  apply (abs_sub_le _ (F.eval p x u a b) _).trans
  change |_-_|+|_-_| ≤ _
  change |_ - F.eval p x u a b| ≤ Indices.maskMass K A.M*E at e
  change |F.eval p x u a b-_| ≤ i.maskError K A.M A.c (Gevrey.order p)⁻¹ D at eF
  unfold Indices.totalError
  linarith only [e,eF]

end PredictiveMemory.BPhysical.ReturnRows
