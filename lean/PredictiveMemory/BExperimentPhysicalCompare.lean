import PredictiveMemory.BExperimentPhysicalBoxes

/-! Uniform comparison inside both interior boxes prior to replacement
of their time moments by exponential differences. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped BigOperators NNReal
namespace PredictiveMemory.CubicExperiment.PhaseGate
open BPhysical ScoreDesign Separated
variable {a c A : ℝ} {s : Scales a} {N S k : ℕ}

def idealBoxPair (D : ScoreDesign k S) (u : Input 1) (l : Fin S) : LeafError.BoxError :=
  fun rw tw rr tr => D.armBox u l (4/100) rw tw * D.armBox u l (5/100) rr tr

def spanCoeff (D : ScoreDesign k S) (P : ReturnRows.Table) (u : Input 1) (a b c d : ℝ) :=
  D.span (b-a)*D.span (d-c)*P.eval u (ends a c) (ends b d)

def momentBoxPair (D : ScoreDesign k S) (P : ReturnRows.Table) (E : Bool → Expansion (Fin (2*k+1))) (u : Input 1) : LeafError.BoxError :=
  fun a b c d => spanCoeff D P u a b c d * momentArm D.depth_pos (E false) u a b * momentArm D.depth_pos (E true) u c d

def wiresBoxPair (D : ScoreDesign k S) (P : ReturnRows.Table) (E : Bool → Expansion (Fin (2*k+1))) (θ : ℝ) (u : Input 1) : LeafError.BoxError :=
  fun a b c d => spanCoeff D P u a b c d * armValue D.depth_pos (E false) θ u a b * armValue D.depth_pos (E true) θ u c d

def lane (i : Bool) : ℝ := if i then 5/100 else 4/100

def endpointsCost (k : ℕ) := ((2:ℝ)^(2*k+1)*10)^2

theorem point_box_bound (F : Table s c A N) (D : ScoreDesign s.k S) (u : Input 1) (l : Fin S)
    (P : ReturnRows.Table) (E : Bool → Expansion (Fin (2*s.k+1)))
    (he : ∀ i x, (E i).value x=polynomialState F D l (lane i) x)
    {ε : ℝ} (hε : 0 ≤ ε)
    (comparison : ∀ w v : ArmTimes s.k, w ∈ armEvents s.k → v ∈ armEvents s.k →
      |D.span (duration w)*D.span (duration v)*P.eval u (ends (start w) (start v)) (ends (finish w) (finish v))*
        (polynomial F D u l (4/100) w*polynomial F D u l (5/100) v) -
        |D.span (duration w)| * |D.span (duration v)| *(spatial D u l (4/100) w*spatial D u l (5/100) v)| ≤
        ε*exp (-(duration w+duration v)/2)) {rw tw rr tr : ℝ} (rw0 : 0 ≤ rw) (rw1 : rw ≤ tw) (rr0 : 0 ≤ rr) (rr1 : rr ≤ tr) :
    |momentBoxPair D P E u rw tw rr tr-idealBoxPair D u l rw tw rr tr| ≤
      (endpointsCost s.k*ε)*spanEnvelope (2*s.k-1) (tw-rw)*spanEnvelope (2*s.k-1) (tr-rr) := by
  let m := 2*s.k-1
  let W := innerBox m rw tw
  let V := innerBox m rr tr
  let C := spanCoeff D P u rw tw rr tr
  let w := polyDensity D.depth_pos (E false) u rw tw
  let v := polyDensity D.depth_pos (E true) u rr tr
  let e := idealDensity D u l (4/100) rw tw
  let f := idealDensity D u l (5/100) rr tr
  let μ : Measure (Endpoint.Internal m × Endpoint.Internal m) := volume.prod volume
  have hw : Continuous w := polyDensity_cont ..
  have hv : Continuous v := polyDensity_cont ..
  have he' : Continuous e := idealDensity_cont ..
  have hf : Continuous f := idealDensity_cont ..
  have box : IsCompact (W ×ˢ V) := isCompact_Icc.prod isCompact_Icc
  let X := fun z : Endpoint.Internal m × Endpoint.Internal m => C*(w z.1*v z.2) - e z.1*f z.2
  have rate : (∫ z in W ×ˢ V,X z ∂μ) = momentBoxPair D P E u rw tw rr tr-idealBoxPair D u l rw tw rr tr := by
    dsimp only [X]
    have c1 : IntegrableOn (fun z => C*(w z.1*v z.2)) (W ×ˢ V) μ := (continuous_const.mul ((hw.comp continuous_fst).mul (hv.comp continuous_snd))).continuousOn.integrableOn_compact (μ:=μ) box
    have c2 : IntegrableOn (fun z => e z.1*f z.2) (W ×ˢ V) μ := ((he'.comp continuous_fst).mul (hf.comp continuous_snd)).continuousOn.integrableOn_compact (μ:=μ) box
    rw [integral_sub c1 c2,integral_const_mul]
    rw [show (∫ z in W ×ˢ V,w z.1*v z.2 ∂μ)=_ from setIntegral_prod_mul ..,
      show (∫ z in W ×ˢ V,e z.1*f z.2 ∂μ)=_ from setIntegral_prod_mul ..]
    change C*((∫ y in innerBox m rw tw,polyDensity _ _ u rw tw y)*(∫ y in innerBox m rr tr,polyDensity _ _ u rr tr y))-
      (∫ y in innerBox m rw tw,idealDensity D u l (4/100) rw tw y)*(∫ y in innerBox m rr tr,idealDensity D u l (5/100) rr tr y)=_
    rw [polyBox _ _ _ rw0 rw1,polyBox _ _ _ rr0 rr1,idealBox,idealBox]
    unfold momentBoxPair idealBoxPair; dsimp only [C]; ring
  have point (z : Endpoint.Internal m × Endpoint.Internal m) (hz : z ∈ W ×ˢ V) :
      |X z| ≤ endpointsCost s.k*ε*exp (-((tw-rw)+(tr-rr))/2) := by
    let x := buildArm s.k D.depth_pos rw tw z.1
    let y := buildArm s.k D.depth_pos rr tr z.2
    have hx := built_events D.depth_pos rw0 rw1 hz.1
    have hy := built_events D.depth_pos rr0 rr1 hz.2
    have ci := comparison x y hx hy
    have bw := flow_bound u x hx
    have br := flow_bound u y hy
    have eqw := poly_eval F D (E false) u l (4/100) (he false) rw0 rw1 _ hz.1
    have eqv := poly_eval F D (E true) u l (5/100) (he true) rr0 rr1 _ hz.2
    have iw := ideal_arm D u l (4/100) x
    have iv := ideal_arm D u l (5/100) y
    have endsx : start x=rw ∧ finish x=tw := ⟨build_first ..,build_last ..⟩
    have endsy : start y=rr ∧ finish y=tr := ⟨build_first ..,build_last ..⟩
    change w z.1=polynomial F D u l (4/100) x*(signedFlow u x*terminalMark u tw) at eqw
    change v z.2=polynomial F D u l (5/100) y*(signedFlow u y*terminalMark u tr) at eqv
    change D.arm u l (4/100) x*terminalMark u (finish x)=_ at iw
    change D.arm u l (5/100) y*terminalMark u (finish y)=_ at iv
    simp only [duration,endsx.1,endsx.2,endsy.1,endsy.2] at ci iw iv bw br
    change e z.1=_ at iw
    change f z.2=_ at iv
    have mul := mul_le_mul ci (mul_le_mul bw br (abs_nonneg _) (by positivity)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg hε (exp_pos _).le)
    change |C*(w z.1*v z.2)-e z.1*f z.2| ≤ _
    rw [eqw,eqv,iw,iv]
    dsimp only [C,spanCoeff,endpointsCost]
    calc _ = _ := (congrArg abs (by ring :
      D.span (tw-rw)*D.span (tr-rr)*P.eval u (ends rw rr) (ends tw tr)*
          (polynomial F D u l (4/100) x*(signedFlow u x*terminalMark u tw)*
           (polynomial F D u l (5/100) y*(signedFlow u y*terminalMark u tr)))-
        |D.span (tw-rw)| *spatial D u l (4/100) x*(signedFlow u x*terminalMark u tw)*
          (|D.span (tr-rr)| *spatial D u l (5/100) y*(signedFlow u y*terminalMark u tr)) =
        (D.span (tw-rw)*D.span (tr-rr)*P.eval u (ends rw rr) (ends tw tr)*
          (polynomial F D u l (4/100) x*polynomial F D u l (5/100) y)-
          |D.span (tw-rw)| *|D.span (tr-rr)| *(spatial D u l (4/100) x*spatial D u l (5/100) y))*
          ((signedFlow u x*terminalMark u tw)*(signedFlow u y*terminalMark u tr))))
         _ ≤ _ := by rw [abs_mul,abs_mul]; exact mul.trans_eq (by ring)
  rw [←rate]
  have z := norm_setIntegral_le_of_norm_le_const (μ:=μ) (s:=W ×ˢ V) (f:=X) (box.measure_lt_top) (fun z hz => (Real.norm_eq_abs _).trans_le (point z hz))
  have sz : μ.real (W ×ˢ V)=(tw-rw)^m*(tr-rr)^m := by
    change (volume.prod volume (W ×ˢ V)).toReal=_
    rw [Measure.prod_prod,ENNReal.toReal_mul]
    dsimp only [W,V,innerBox]
    rw [Real.volume_Icc_pi_toReal (show (fun _ : Fin m => rw) ≤ fun _ => tw from fun _ => rw1),
      Real.volume_Icc_pi_toReal (show (fun _ : Fin m => rr) ≤ fun _ => tr from fun _ => rr1)]
    simp
  rw [Real.norm_eq_abs,sz] at z
  apply z.trans_eq
  unfold spanEnvelope
  rw [show -((tw-rw)+(tr-rr))/2=(-(tw-rw)/2)+(-(tr-rr)/2) by ring,exp_add]; ring

end PredictiveMemory.CubicExperiment.PhaseGate
