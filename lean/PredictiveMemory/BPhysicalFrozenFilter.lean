import PredictiveMemory.BPhysicalCrossingCount
import PredictiveMemory.Restart

/-! The two auxiliary signals used to label actual crossings. Their
initial values incorporate the constant prehistory at rest. -/
noncomputable section
open Set MeasureTheory Real Filter
namespace PredictiveMemory.BPhysical.ReturnGeometry
open CubicExperiment Bilinear

private theorem pcont (u : Input 1) : Continuous (position u) :=
  continuous_iff_continuousAt.mpr fun t => (position_hasDerivAt u t).continuousAt

@[simp] theorem velocity_zero (u : Input 1) : velocity u 0 = 0 := by simp [velocity,firstAddress,secondAddress]
@[simp] theorem position_zero (u : Input 1) : position u 0 = 0 := by simp [position,firstAddress,secondAddress]

def mass (u : Input 1) (χ : ℝ → ℝ) (l : ℝ) : ℝ → ℝ :=
  response l (χ 0) fun q => l*χ (position u q)
def weighted (u : Input 1) (χ : ℝ → ℝ) (l : ℝ) : ℝ → ℝ :=
  response l 0 fun q => l*χ (position u q)*velocity u q

private theorem homogeneous {f : ℝ → ℝ} (l x e t : ℝ) (h : e ≤ t) (hf : Continuous f)
    (hz : ∀ q ∈ Icc e t, f q = 0) :
    response l x f t = exp (-l*(t-e))*response l x f e := by
  have hr := response_restart l x e (t-e) f (fun a b => hf.intervalIntegrable a b)
  rw [show e+(t-e)=t by ring] at hr
  rw [hr,response_duhamel]
  have hi : (∫ q in (0:ℝ)..(t-e), exp (-l*(t-e-q))*f (e+q)) = 0 := by
    trans ∫ _q in (0:ℝ)..(t-e), (0:ℝ)
    · apply intervalIntegral.integral_congr
      intro q hq
      rw [uIcc_of_le (sub_nonneg.mpr h)] at hq
      dsimp only
      rw [hz (e+q) ⟨by linarith [hq.1],by linarith [hq.2]⟩,mul_zero]
    · simp
  rw [hi,add_zero]

theorem frozen {u : Input 1} {a b L R c l : ℝ} (C : Crossing u a b L R c)
    (hc : 0 ≤ c) {χ : ℝ → ℝ} (hχ : Continuous χ) (hz : ∀ x ∈ Icc L R, χ x = 0)
    {t : ℝ} (ht : t ∈ Icc C.entry C.exitTime) :
    mass u χ l t = exp (-l*(t-C.entry))*mass u χ l C.entry ∧
    weighted u χ l t = exp (-l*(t-C.entry))*weighted u χ l C.entry := by
  have hpos := pcont u
  have hvel := velocity_continuous u
  have hq (q : ℝ) (hq : q ∈ Icc C.entry t) := hz _ (C.inside hc ⟨hq.1,hq.2.trans ht.2⟩)
  exact ⟨homogeneous l (χ 0) C.entry t ht.1 (by fun_prop) (fun q h => by simp [hq q h]),
    homogeneous l 0 C.entry t ht.1 (by fun_prop) (fun q h => by simp [hq q h])⟩

/-- The extent to which the filters disagree with the present velocity is
uniformly bounded even when the elapsed time is shorter than one filter time. -/
theorem tracking (u : Input 1) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hbox : ∀ x, χ x ∈ Icc (0:ℝ) 1) {l t : ℝ} (hl : 0 < l) (ht : 0 ≤ t) :
    |weighted u χ l t - mass u χ l t*velocity u t| ≤ 2/l := by
  let k := fun q : ℝ => exp (-l*(t-q))
  let g := fun q : ℝ => k q*(l*χ (position u q))
  have hpos := pcont u
  have hvel := velocity_continuous u
  have gcont : Continuous g := by dsimp [g,k]; fun_prop
  have eq : weighted u χ l t-mass u χ l t*velocity u t =
      -(exp (-l*t)*χ 0*velocity u t) + ∫ q in (0:ℝ)..t, g q*(velocity u q-velocity u t) := by
    rw [weighted,mass,response_duhamel,response_duhamel,mul_zero,zero_add,add_mul,
      ← intervalIntegral.integral_mul_const]
    have he : (∫ q in (0:ℝ)..t, exp (-l*(t-q))*(l*χ (position u q)*velocity u q)) -
        (∫ q in (0:ℝ)..t, exp (-l*(t-q))*(l*χ (position u q))*velocity u t) =
        ∫ q in (0:ℝ)..t, g q*(velocity u q-velocity u t) := by
      rw [← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable ..)
        ((by fun_prop : Continuous _).intervalIntegrable ..)]
      apply intervalIntegral.integral_congr
      intro q _; dsimp [g,k]; ring
    linarith
  have hfirst : |-(exp (-l*t)*χ 0*velocity u t)| ≤ exp (-l*t)*(2*t) := by
    have hv := velocity_lipschitz u (a:=0) le_rfl ht
    simp [abs_of_nonneg ht] at hv
    rw [abs_neg,abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_of_nonneg (hbox 0).1,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) (hbox 0).2).trans hv) (exp_pos _).le
  have hbound : |∫ q in (0:ℝ)..t, g q*(velocity u q-velocity u t)| ≤
      ∫ q in (0:ℝ)..t, k q*(l*(2*(t-q))) := by
    apply (intervalIntegral.abs_integral_le_integral_abs ht).trans
    apply intervalIntegral.integral_mono_on ht ((gcont.mul (hvel.sub continuous_const)).abs.intervalIntegrable ..)
      ((by dsimp [k]; fun_prop : Continuous _).intervalIntegrable ..)
    intro q hq
    have hk : 0 ≤ k q := (exp_pos _).le
    have hv := velocity_lipschitz u ht hq.1
    rw [abs_of_nonpos (by linarith [hq.2] : q-t ≤ 0)] at hv
    change |g q*(velocity u q-velocity u t)| ≤ _
    rw [abs_mul,abs_of_nonneg (mul_nonneg hk (mul_nonneg hl.le (hbox _).1))]
    calc
      _ = k q*(l*(χ (position u q)*|velocity u q-velocity u t|)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hk
        apply mul_le_mul_of_nonneg_left _ hl.le
        exact (mul_le_of_le_one_left (abs_nonneg _) (hbox _).2).trans (by linarith)
  have hmass : (∫ q in (0:ℝ)..t, k q*(l*(2*(t-q)))) =
      2/l - exp (-l*t)*(2*t+2/l) := by
    let prim := fun q : ℝ => k q*(2*(t-q)+2/l)
    have hd (q : ℝ) : HasDerivAt prim (k q*(l*(2*(t-q)))) q := by
      have hq := (hasDerivAt_const q t).sub (hasDerivAt_id q)
      convert (hq.const_mul (-l)).exp.mul (((hq.const_mul 2).add_const (2/l))) using 1
      dsimp [k]
      field_simp; ring
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t) (fun q _ => hd q)
      ((by dsimp [k]; fun_prop : Continuous _).intervalIntegrable ..)
    simpa [prim,k] using he
  rw [eq]
  apply (abs_add_le ..).trans
  rw [hmass] at hbound
  have hposTerm := mul_nonneg (exp_pos (-l*t)).le (by positivity : 0 ≤ 2/l)
  linarith

/-- At an entry the previous interval of length one filter time was
outside the detector, even when there were earlier visits. -/
theorem entry_mass {u : Input 1} {a b L R c l d : ℝ} (C : Crossing u a b L R c)
    (ha : 0 ≤ a) (hc : 0 < c) (hl : 0 < l) (hfast : 4/l ≤ c/2) (hclear : d ≤ c/l)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hn : ∀ x, 0 ≤ χ x) (hone : ∀ x, x ≤ L-d → χ x = 1) :
    exp (-1)-exp (-2) ≤ mass u χ l C.entry := by
  let e := C.entry
  have he : 0 ≤ e := ha.trans C.first
  have heV : c ≤ velocity u e := C.forward _ (left_mem_Icc.mpr C.ordered.le)
  have h := velocity_lipschitz u (a:=0) le_rfl he
  simp only [velocity_zero,sub_zero,abs_of_nonneg he] at h
  have htwo : 2/l = 2*(1/l) := by ring
  have hfour : 4/l = 4*(1/l) := by ring
  have hstart : 0 ≤ e-2/l := by linarith [le_abs_self (velocity u e),one_div_pos.mpr hl]
  have hv {q : ℝ} (h₁ : e-2/l ≤ q) (h₂ : q ≤ e) : c/2 ≤ velocity u q := by
    apply speed u he (hstart.trans h₁) (δ:=2/l) (by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr h₂)]; linarith
  have hbefore {q : ℝ} (hq : q ∈ Icc (e-2/l) (e-1/l)) : χ (position u q) = 1 := by
    apply hone
    have hp : q ≤ e := by linarith [hq.2,one_div_pos.mpr hl]
    have hm := move u hp fun r hr => hv (hq.1.trans hr.1) hr.2
    change 2*(c/2)*(e-q) ≤ position u e-position u q at hm
    rw [show position u e=L from C.left] at hm
    have hq' : 1/l ≤ e-q := by linarith [hq.2]
    nlinarith [mul_le_mul_of_nonneg_left hq' hc.le, show c*(1/l)=c/l by ring]
  let f := fun q : ℝ => exp (-l*(e-q))*(l*χ (position u q))
  have hpos := pcont u
  have hn' (q : ℝ) : 0 ≤ f q := mul_nonneg (exp_pos _).le (mul_nonneg hl.le (hn _))
  have hsub := intervalIntegral.integral_mono_interval (μ:=volume) hstart
    (show e-2/l ≤ e-1/l by linarith [one_div_pos.mpr hl]) (show e-1/l ≤ e by linarith [one_div_pos.mpr hl])
    (Eventually.of_forall hn') ((by dsimp [f]; fun_prop : Continuous f).intervalIntegrable ..)
  have hsmall : (∫ q in (e-2/l)..(e-1/l), f q) = exp (-1)-exp (-2) := by
    have eq : (∫ q in (e-2/l)..(e-1/l), f q) =
        ∫ q in (e-2/l)..(e-1/l), exp (-l*(e-q))*l := by
      apply intervalIntegral.integral_congr
      intro q hq
      rw [uIcc_of_le (by linarith [one_div_pos.mpr hl])] at hq
      simp [f,hbefore hq]
    rw [eq]
    have hd (q : ℝ) : HasDerivAt (fun r => exp (-l*(e-r))) (exp (-l*(e-q))*l) q := by
      convert (((hasDerivAt_const q e).sub (hasDerivAt_id q)).const_mul (-l)).exp using 1; dsimp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hd q) ((by fun_prop : Continuous _).intervalIntegrable ..)]
    congr 2 <;> field_simp <;> ring
  rw [hsmall] at hsub
  rw [mass,response_duhamel]
  exact hsub.trans (le_add_of_nonneg_left (mul_nonneg (exp_pos _).le (hn 0)))

end PredictiveMemory.BPhysical.ReturnGeometry
