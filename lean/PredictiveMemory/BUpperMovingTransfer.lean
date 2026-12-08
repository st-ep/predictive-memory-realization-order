import PredictiveMemory.BUpperRecorderCopies

/-! A permanent register may track its group's varying Lipschitz summary
through the recording phase. The integrating factor makes the mass of the
past and the new target explicit, independently of the number of reuses. -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

private theorem primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (a t : ℝ) :
    HasDerivAt (fun s => ∫ r in a..s, f r) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a t) hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem moving_transfer_bound {x F ρ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hρ : Continuous ρ) (hn : ∀ s ∈ Icc a b, 0 ≤ ρ s) (hF : ContinuousOn F (Icc a b))
    (hx : Upper.OnCell x (fun s => ρ s*(F s-x s)) a b)
    (c E : ℝ) (hE : ∀ s ∈ Icc a b, |F s-c| ≤ E) :
    let decay := exp (-(∫ s in a..b,ρ s))
    |x b-c| ≤ decay*|x a-c| + (1-decay)*E := by
  let rate := fun t => ∫ s in a..t,ρ s
  let e := fun t => exp (rate t)
  have de t : HasDerivAt e (ρ t*e t) t := (primitive_deriv hρ a t).exp.congr_deriv (mul_comm _ _)
  have ec : Continuous e := continuous_iff_continuousAt.mpr fun t => (de t).continuousAt
  let clipTime := projIcc a b hab
  let f := fun t => ρ t*(F (clipTime t).val-x (clipTime t).val)
  have fc : Continuous f := hρ.mul (((continuousOn_iff_continuous_restrict.mp hF).comp continuous_projIcc).sub
    ((continuousOn_iff_continuous_restrict.mp hx.continuousOn).comp continuous_projIcc))
  let v := fun t => x a + ∫ s in a..t,f s
  have dv t : HasDerivAt v (f t) t := (primitive_deriv fc a t).const_add _
  have hclip s (hs : s ∈ Icc a b) : (clipTime s).val=s := congrArg Subtype.val (projIcc_of_mem hab hs)
  have heq s (hs : s ∈ Icc a b) : v s=x s := by
    apply Eq.trans _ (hx.eqn s hs).symm
    apply congrArg (x a+·)
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.1]
    intro l hl
    change ρ l*(F (clipTime l).val-x (clipTime l).val) = _
    rw [hclip l ⟨hl.1,hl.2.trans hs.2⟩]
  let K := fun s => ρ s*e s
  let g := fun s => K s*(F s-c)
  have hg : ContinuousOn g (Icc a b) := (hρ.mul ec).continuousOn.mul (hF.sub continuousOn_const)
  have dprod (s : ℝ) (hs : s ∈ uIcc a b) : HasDerivAt (fun t => e t*(v t-c)) (g s) s := by
    rw [uIcc_of_le hab] at hs
    have hh := (de s).mul ((dv s).sub_const c)
    convert hh using 1
    simp only [g,K,f,hclip s hs,heq s hs]
    ring
  have hprod := intervalIntegral.integral_eq_sub_of_hasDerivAt dprod (hg.intervalIntegrable_of_Icc hab)
  have hmass := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s (_ : s ∈ uIcc a b) => de s)
    ((hρ.mul ec).intervalIntegrable a b)
  have e₀ : e a=1 := by simp [e,rate]
  rw [heq b (right_mem_Icc.mpr hab),heq a (left_mem_Icc.mpr hab),e₀,one_mul] at hprod
  rw [e₀] at hmass
  have hnK s (hs : s ∈ Icc a b) : 0 ≤ K s := mul_nonneg (hn s hs) (exp_pos _).le
  have hforce : |∫ s in a..b,g s| ≤ (e b-1)*E := by
    apply (intervalIntegral.abs_integral_le_integral_abs hab).trans
    calc
      _ ≤ ∫ s in a..b, K s*E := by
            apply intervalIntegral.integral_mono_on hab (hg.abs.intervalIntegrable_of_Icc hab) (((hρ.mul ec).mul continuous_const).intervalIntegrable a b)
            intro s hs
            change |K s*(F s-c)| ≤ K s*E
            rw [abs_mul,abs_of_nonneg (hnK s hs)]
            exact mul_le_mul_of_nonneg_left (hE s hs) (hnK s hs)
      _ = _ := by rw [intervalIntegral.integral_mul_const,←hmass]
  have hbase := abs_add_le (x a-c) (∫ s in a..b,g s)
  have hsum : e b*(x b-c) = (x a-c)+(∫ s in a..b,g s) := by linarith only [hprod]
  rw [←hsum,abs_mul,abs_of_pos (exp_pos _)] at hbase
  let decay := exp (-(rate b))
  have hid : decay*e b=1 := by simp [decay,e,exp_neg]
  have h := mul_le_mul_of_nonneg_left (hbase.trans (add_le_add (le_refl _) hforce)) (show 0 ≤ decay from (exp_pos _).le)
  change |x b-c| ≤ decay*|x a-c|+(1-decay)*E
  calc
    _ = decay*(e b*|x b-c|) := by rw [←mul_assoc,hid,one_mul]
    _ ≤ _ := h
    _ = _ := by linear_combination E*hid

end PredictiveMemory.Cubic
