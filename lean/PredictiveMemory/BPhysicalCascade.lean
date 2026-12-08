import PredictiveMemory.BPhysicalUnit

/-! Four ordered physical insertion registers after the address pair and the
continuously driven return filters. The functions supplied here include the
small couplings of a fixed summand. -/

noncomputable section
open Set Real
namespace PredictiveMemory.BPhysical

/-- A real scalar function on the cube together with its bounded holomorphic
continuation to the model tube. -/
structure TubeFunction (n : ℕ) (B : ℝ) where
  val : State n → ℝ
  ext : (Fin n → ℂ) → ℂ
  holo : DifferentiableOn ℂ ext (tube n)
  bound : ∀ z ∈ tube n, ‖ext z‖ ≤ B
  real_eq : ∀ x ∈ cube n, ext (fun j => (x j : ℂ)) = (val x : ℂ)

namespace TubeFunction

def zero (n : ℕ) : TubeFunction n 0 :=
  ⟨fun _ => 0,fun _ => 0,differentiableOn_const _,by simp,by simp⟩

def coord {n : ℕ} (i : Fin n) : TubeFunction n 2 where
  val := fun x => x i
  ext := fun z => z i
  holo := (differentiable_apply i).differentiableOn
  bound z hz := by
    obtain ⟨x,hx,h⟩ := hz
    have htri := norm_add_le (z i - (x i : ℂ)) (x i : ℂ)
    rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at htri
    linarith [h i,hx i]
  real_eq _ _ := rfl

def add {n : ℕ} {a b : ℝ} (f : TubeFunction n a) (g : TubeFunction n b) :
    TubeFunction n (a+b) where
  val x := f.val x + g.val x
  ext z := f.ext z + g.ext z
  holo := f.holo.add g.holo
  bound z hz := (norm_add_le ..).trans (add_le_add (f.bound z hz) (g.bound z hz))
  real_eq x hx := by simp [f.real_eq _ hx,g.real_eq _ hx]

def mul {n : ℕ} {a b : ℝ} (f : TubeFunction n a) (g : TubeFunction n b) :
    TubeFunction n (a*b) where
  val x := f.val x * g.val x
  ext z := f.ext z * g.ext z
  holo := f.holo.mul g.holo
  bound z hz := by
    rw [norm_mul]
    exact mul_le_mul (f.bound z hz) (g.bound z hz) (norm_nonneg _) ((norm_nonneg _).trans (f.bound z hz))
  real_eq x hx := by simp [f.real_eq _ hx,g.real_eq _ hx]

/-- A factor of the first `k` coordinates may neither inspect nor alter
the remaining coordinates when lifted into the physical state. -/
def first {k n : ℕ} {B : ℝ} (f : TubeFunction k B) (h : k ≤ n) : TubeFunction n B where
  val x := f.val (fun i => x (i.castLE h))
  ext z := f.ext (fun i => z (i.castLE h))
  holo := by
    apply f.holo.comp (f:=fun (z : Fin n → ℂ) (i : Fin k) => z (i.castLE h))
    · exact (by fun_prop : Differentiable ℂ _).differentiableOn
    · rintro z ⟨x,hx,hz⟩
      exact ⟨fun i => x (i.castLE h),fun i => hx _,fun i => hz _⟩
  bound z hz := by
    apply f.bound
    obtain ⟨x,hx,hz⟩ := hz
    exact ⟨fun i => x (i.castLE h),fun i => hx _,fun i => hz _⟩
  real_eq x hx := f.real_eq _ (fun i => hx (i.castLE h))

def widen {n : ℕ} {a b : ℝ} (f : TubeFunction n a) (h : a ≤ b) : TubeFunction n b :=
  {f with bound := fun z hz => (f.bound z hz).trans h}

theorem normalized {n : ℕ} (f : TubeFunction n 20) : HasNormalizedExtension f.val :=
  ⟨f.ext,f.holo,f.bound,f.real_eq⟩

end TubeFunction

/-- The write and read drift corrections use the two addresses and the two
centered filters. Insertions at times 2 and 4 have an affine input term. -/
structure Cascade where
  rate : Fin 6 → ℝ
  rate_mem : ∀ i, rate i ∈ Icc 1 2
  filter : Fin 2 → TubeFunction 2 1
  filter_rest : ∀ i, (filter i).val 0 = 0
  modW : TubeFunction 4 1
  modR : TubeFunction 4 1
  enter : TubeFunction 2 1
  enter_rest : enter.val 0 = 0
  closeW : TubeFunction 2 1
  closeWInput : TubeFunction 2 1
  openR : TubeFunction 2 1
  closeR : TubeFunction 2 1
  closeRInput : TubeFunction 2 1

namespace Cascade

private abbrev onAddr (f : TubeFunction 2 1) : TubeFunction 8 1 := f.first (by decide)
private abbrev onFilters (f : TubeFunction 4 1) : TubeFunction 8 1 := f.first (by decide)
private abbrev z (i : Fin 8) := TubeFunction.coord i
private abbrev silent := (TubeFunction.zero 8).widen (show (0:ℝ) ≤ 20 by norm_num)

private def drifts (C : Cascade) : Fin 8 → TubeFunction 8 20 :=
  ![silent,silent, (onAddr (C.filter 0)).widen (by norm_num), (onAddr (C.filter 1)).widen (by norm_num),
    (((onFilters C.modW).mul (z 4)).add (onAddr C.enter)).widen (by norm_num),
    ((onAddr C.closeW).mul (z 4)).widen (by norm_num),
    (((onFilters C.modR).mul (z 6)).add ((onAddr C.openR).mul (z 5))).widen (by norm_num),
    ((onAddr C.closeR).mul (z 6)).widen (by norm_num)]

private def actuators (C : Cascade) : Fin 8 → TubeFunction 8 20 :=
  ![silent,silent,silent,silent,silent,
    ((onAddr C.closeWInput).mul (z 4)).widen (by norm_num),silent,
    ((onAddr C.closeRInput).mul (z 6)).widen (by norm_num)]

/-- Physical poles in order of the address pair, the two filters, and the four
insertions. The independent address poles are exactly one and two. -/
def coefficients (C : Cascade) : DampedCoefficients where
  rate := ![1,2,C.rate 0,C.rate 1,C.rate 2,C.rate 3,C.rate 4,C.rate 5]
  rate_mem := by
    intro i
    fin_cases i <;> first | exact C.rate_mem _ | norm_num [Set.mem_Icc]
  bias := ![1/2,1,0,0,0,0,0,0]
  bias_bound := by
    intro i
    fin_cases i <;> norm_num <;> linarith [(C.rate_mem 0).1,(C.rate_mem 1).1,
      (C.rate_mem 2).1,(C.rate_mem 3).1,(C.rate_mem 4).1,(C.rate_mem 5).1]
  f i := (C.drifts i).val
  g i := (C.actuators i).val
  f_holo i := (C.drifts i).normalized
  g_holo i := (C.actuators i).normalized
  f_rest := by
    intro i
    fin_cases i <;> simp [drifts,TubeFunction.widen,TubeFunction.first,TubeFunction.coord,
      TubeFunction.zero,TubeFunction.mul,TubeFunction.add] <;> first
        | exact C.enter_rest | exact C.filter_rest 0 | exact C.filter_rest 1

/-- Physical member for a single signed summand. It has exactly eight
coordinates, a normalized observation of coordinate 7 and uniform contraction
on every finite-horizon solution of its measurable controlled dynamics. -/
def unit (C : Cascade) : NormalizedUnit 8 1 := C.coefficients.unit

/-- The eight controlled right hand sides on the real physical cube. The first
two filters depend on the addresses alone. The four registers are ordered,
and only the second and fourth insertions have a direct input term. -/
def field (C : Cascade) (x : State 8) (u : Control 1) : State 8 :=
  let a : State 2 := fun i => x (i.castLE (by decide))
  let b : State 4 := fun i => x (i.castLE (by decide))
  ![-x 0 + u.val 0/2, -2*x 1 + u.val 0,
    -C.rate 0*x 2 + (C.filter 0).val a/8192,
    -C.rate 1*x 3 + (C.filter 1).val a/8192,
    (-C.rate 2 + C.modW.val b/8192)*x 4 + C.enter.val a/8192,
    -C.rate 3*x 5 + (C.closeW.val a + u.val 0*C.closeWInput.val a)*x 4/8192,
    (-C.rate 4 + C.modR.val b/8192)*x 6 + C.openR.val a*x 5/8192,
    -C.rate 5*x 7 + (C.closeR.val a + u.val 0*C.closeRInput.val a)*x 6/8192]

theorem unit_field (C : Cascade) {x : State 8} (hx : x ∈ cube 8) (u : Control 1) :
    C.unit.field x u = C.field x u := by
  ext1 i
  change C.coefficients.law.field x u i = C.field x u i
  rw [C.coefficients.field_eq]
  have hp : (Upper.project x).val = x := congrArg Subtype.val (Upper.project_fix ⟨x,hx⟩)
  fin_cases i <;>
    simp [coefficients, DampedCoefficients.residual, drifts, actuators, field,
      TubeFunction.widen, TubeFunction.first, TubeFunction.coord, TubeFunction.zero,
      TubeFunction.mul, TubeFunction.add, hp] <;> ring

end Cascade
end PredictiveMemory.BPhysical
