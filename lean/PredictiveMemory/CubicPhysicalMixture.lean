import PredictiveMemory.CubicPhysicalRowRegular

/-! Multiplying the sampled gate, delay, return and smoothing sums gives
one fixed finite list of physical laws. Normalization charges each absolute
coefficient once. -/
noncomputable section
open Real Set Filter Finset
open scoped NNReal
namespace PredictiveMemory.CubicExperiment.PhaseGate
open BPhysical Packing Separated ScoreDesign

structure Mixture where
  Atom : Type
  [finite : Fintype Atom]
  coeff : Atom → ℝ
attribute [instance] Mixture.finite

def Mixture.apply (M : Mixture) (f : M.Atom → ℝ) := ∑ i,M.coeff i*f i
def Mixture.mass (M : Mixture) := ∑ i,|M.coeff i|
def Mixture.cross (M N : Mixture) : Mixture := ⟨M.Atom × N.Atom,fun i => M.coeff i.1*N.coeff i.2⟩

theorem Mixture.cross_value (M N : Mixture) (f : M.Atom → ℝ) (g : N.Atom → ℝ) :
    (M.cross N).apply (fun i => f i.1*g i.2)=M.apply f*N.apply g := by
  simp only [Mixture.cross,Mixture.apply,Fintype.sum_prod_type]
  rw [sum_mul]; apply sum_congr rfl; intro a _; rw [mul_sum]
  apply sum_congr rfl; intro b _; ring

theorem Mixture.cross_mass (M N : Mixture) : (M.cross N).mass=M.mass*N.mass := by
  simp only [Mixture.cross,Mixture.mass,Fintype.sum_prod_type,abs_mul,← mul_sum,← sum_mul]

def PoleSeries.mix (P : Packing.PoleSeries) : Mixture := ⟨P.Atom,P.weight⟩
def returnMix (P : ReturnRows.Table) : Mixture := ⟨P.Terms,P.weight⟩
def spatialMix {k : ℕ} (E : Expansion (Fin (2*k+1))) : Mixture :=
  ⟨E.Atom,fun i => boxPrice k*E.weight i⟩
def maskMix (m : ℕ) (θ : ℝ) : Mixture := ⟨Mask m,maskWeight θ⟩
def armMix {k : ℕ} (E : Expansion (Fin (2*k+1))) (θ : ℝ) :=
  (spatialMix E).cross (maskMix (2*k-1) θ)

theorem armMix_value {k : ℕ} (hk : 0 < k) (E : Expansion (Fin (2*k+1))) (θ : ℝ) (u : Input 1) (b e : ℝ) :
    (armMix E θ).apply (fun i => (Wires.ofRow hk (E.field i.1)).sample θ i.2 u b e)=
      armValue hk E θ u b e := by
  simp only [armMix,Mixture.cross,Mixture.apply,spatialMix,maskMix,Fintype.sum_prod_type,armValue,Wires.sample_sum,mul_sum]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _; ring

theorem armMix_mass {k : ℕ} (E : Expansion (Fin (2*k+1))) {θ : ℝ} (hθ : 0 < θ) :
    (armMix E θ).mass=boxPrice k*E.mass*(2/θ)^(2*k-1) := by
  rw [armMix,Mixture.cross_mass]
  dsimp only [spatialMix,Mixture.mass,maskMix]
  rw [weight_sum hθ]
  simp [boxPrice,Expansion.mass,abs_mul,← mul_sum]

variable {k S : ℕ} {D : ScoreDesign k S}

/-- Atom ordering follows the parentheses of the pointwise comparison. -/
def leafMix (P : KernelSeries D) (T : ReturnRows.Table) (E : Bool → Expansion (Fin (2*k+1))) (θ : ℝ) :=
  (PoleSeries.mix P.smoothing).cross ((PoleSeries.mix P.delay).cross
    (((((PoleSeries.mix P.span).cross (PoleSeries.mix P.span)).cross (returnMix T)).cross
      (armMix (E false) θ)).cross (armMix (E true) θ)))

abbrev LeafAtom (P : KernelSeries D) (T : ReturnRows.Table) (E : Bool → Expansion (Fin (2*k+1))) (θ : ℝ) :=
  (leafMix P T E θ).Atom

def ratesOf (P : KernelSeries D) {T E θ} (i : LeafAtom P T E θ) : Fin 4 → ℝ :=
  ![P.span.rate i.2.2.1.1.1.1,P.delay.rate i.2.1,P.span.rate i.2.2.1.1.1.2,P.smoothing.rate i.1]
theorem ratesOf_mem (P : KernelSeries D) {T E θ} (i : LeafAtom P T E θ) (j : Fin 4) : ratesOf P i j ∈ Set.Icc 1 2 := by
  fin_cases j <;> first | exact P.span.range _ | exact P.delay.range _ | exact P.smoothing.range _

def actual (P : KernelSeries D) (T : ReturnRows.Table) (E : Bool → Expansion (Fin (2*k+1))) {θ : ℝ}
    (i : LeafAtom P T E θ) (hθ : 0 < θ) (hcap : 16384*((2*k-1:ℕ):ℝ)*θ ≤ 1) : Cascade :=
  installed (T.row i.2.2.1.1.2) (Wires.ofRow D.depth_pos ((E false).field i.2.2.1.2.1))
    (Wires.ofRow D.depth_pos ((E true).field i.2.2.2.1)) θ i.2.2.1.2.2 i.2.2.2.2 hθ hcap (ratesOf P i) (ratesOf_mem P i)

def kernel (P : KernelSeries D) (T : ReturnRows.Table) (E : Bool → Expansion (Fin (2*k+1))) {θ : ℝ}
    (i : LeafAtom P T E θ) (u : Input 1) (t : ℝ) : LeafError.BoxError :=
  rowKernel (T.row i.2.2.1.1.2) (Wires.ofRow D.depth_pos ((E false).field i.2.2.1.2.1))
    (Wires.ofRow D.depth_pos ((E true).field i.2.2.2.1)) θ i.2.2.1.2.2 i.2.2.2.2 (ratesOf P i) u t

theorem leaf_integrand (P : KernelSeries D) (T : ReturnRows.Table) (E : Bool → Expansion (Fin (2*k+1)))
    (θ : ℝ) (u : Input 1) (t a b c d : ℝ) :
    (leafMix P T E θ).apply (fun i => kernel P T E i u t a b c d) =
      D.smoothing (t-d)*(D.delay (c-b)*(D.span (b-a)*D.span (d-c)*T.eval u (ends a c) (ends b d)*
       armValue D.depth_pos (E false) θ u a b*armValue D.depth_pos (E true) θ u c d)) := by
  let osc := fun (Q : Packing.PoleSeries) (z : ℝ) (i : Q.Atom) => exp (-Q.rate i*z)
  let f := osc P.span (b-a)
  let g := osc P.span (d-c)
  let k := osc P.delay (c-b)
  let z := osc P.smoothing (t-d)
  let ret := fun i => (T.row i).multiplier u (ends a c) (ends b d)
  let arm := fun side (t0 t1 : ℝ) (i : (armMix (E side) θ).Atom) =>
    (Wires.ofRow D.depth_pos ((E side).field i.1)).sample θ i.2 u t0 t1
  let W := arm false a b
  let V := arm true c d
  let M := (PoleSeries.mix P.span).cross (PoleSeries.mix P.span)
  let mr := M.cross (returnMix T)
  let mw := mr.cross (armMix (E false) θ)
  let mv := mw.cross (armMix (E true) θ)
  let mk := (PoleSeries.mix P.delay).cross mv
  let fp := fun i : M.Atom => f i.1*g i.2
  let fr := fun i : mr.Atom => fp i.1*ret i.2
  let fw := fun i : mw.Atom => fr i.1*W i.2
  let fv := fun i : mv.Atom => fw i.1*V i.2
  let fk := fun i : mk.Atom => k i.1*fv i.2
  change ((PoleSeries.mix P.smoothing).cross mk).apply (fun i => z i.1*fk i.2)=_
  rw [Mixture.cross_value (PoleSeries.mix P.smoothing) mk z fk,show mk.apply fk = _ from Mixture.cross_value (PoleSeries.mix P.delay) mv k fv,
    show mv.apply fv = _ from Mixture.cross_value mw (armMix (E true) θ) fw V,show mw.apply fw = _ from Mixture.cross_value mr (armMix (E false) θ) fr W,
    show mr.apply fr = _ from Mixture.cross_value M (returnMix T) fp ret,show M.apply fp = _ from Mixture.cross_value (PoleSeries.mix P.span) (PoleSeries.mix P.span) f g]
  rw [show (armMix (E false) θ).apply W = _ from armMix_value D.depth_pos _ θ u a b,
    show (armMix (E true) θ).apply V = _ from armMix_value D.depth_pos _ θ u c d,
    P.smoothing_eq,P.delay_eq,P.span_eq,P.span_eq]
  rfl

theorem leaf_mass (P : KernelSeries D) (T : ReturnRows.Table) (E : Bool → Expansion (Fin (2*k+1)))
    {θ : ℝ} (hp : 0 < θ) : (leafMix P T E θ).mass=
      P.span.mass^2*P.delay.mass*P.smoothing.mass*T.mass*
        (boxPrice k*(E false).mass*(2/θ)^(2*k-1))*(boxPrice k*(E true).mass*(2/θ)^(2*k-1)) := by
  simp only [leafMix,Mixture.cross_mass,armMix_mass _ hp]
  change _= _
  dsimp only [PoleSeries.mix,returnMix,Mixture.mass,Packing.PoleSeries.mass,ReturnRows.Table.mass]
  ring

theorem leaf_law (P : KernelSeries D) (T : ReturnRows.Table) (E : Bool → Expansion (Fin (2*k+1)))
    {θ : ℝ} (hθ : 0 < θ) (hcap : 16384*((2*k-1:ℕ):ℝ)*θ ≤ 1) (u : Input 1) (t : ℝ≥0) :
    (leafMix P T E θ).apply (fun i => (actual P T E i hθ hcap).term u t / (1/8192)^4)=
      LeafError.value D.smoothing D.delay (fun rw tw rr tr => D.span (tw-rw)*D.span (tr-rr)*
        T.eval u (ends rw rr) (ends tw tr)*armValue D.depth_pos (E false) θ u rw tw*
        armValue D.depth_pos (E true) θ u rr tr) t := by
  let M := leafMix P T E θ
  let f := fun i : M.Atom => kernel P T E i u t
  have cr (i : M.Atom) : (actual P T E i hθ hcap).term u t/(1/8192)^4=plain (f i) t := by
    apply installed_term; exact t.coe_nonneg
  have reg (i : M.Atom) : Regular (quad (project (fun a b c d => M.coeff i * f i a b c d))) :=
    (Regular.of_cont continuous_const).mul (regular_row _ (actual P T E i hθ hcap) _ _ _ _ _ _ _ _)
  rw [plain_reweight]
  have he : plain (fun a b c d => ∑ i : M.Atom,M.coeff i*f i a b c d) t =
      ∑ i : M.Atom,plain (fun a b c d => M.coeff i*f i a b c d) t :=
    value_sum_regular _ continuous_const continuous_const t.coe_nonneg reg
  change (∑ i : M.Atom, M.coeff i*((actual P T E i hθ hcap).term u t/(1/8192)^4))=_
  simp_rw [cr,← plain_scale]; rw [← he]
  apply value_congr _ _ _ _ t.coe_nonneg; intro a b c d _ _ _ _ _
  exact leaf_integrand P T E θ u t a b c d

end PredictiveMemory.CubicExperiment.PhaseGate
