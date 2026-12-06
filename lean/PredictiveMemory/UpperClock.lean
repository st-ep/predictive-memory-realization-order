import PredictiveMemory.MeasurableODE
import PredictiveMemory.ExactPredictor

/-! Turn a time-dependent register system into an initialized autonomous
predictor with one extra coordinate, on global measurable controls. -/
noncomputable section
open Set MeasureTheory Metric
open scoped NNReal Topology
namespace PredictiveMemory.Upper

private theorem tail_lip {r : ℕ} :
    LipschitzWith 1 (fun x : State (r+1) => fun i : Fin r => x i.succ) :=
  LipschitzWith.of_edist_le fun x y => edist_pi_le_iff.mpr fun i => edist_le_pi_edist x y i.succ

/-- The clock is the first coordinate. The rest of the predictor state is
exactly the prescribed register vector; no future control enters its readout. -/
theorem clocked_realization {r m : ℕ} (F : ℝ → State r → Control m → State r)
    (reg : LocallyLipschitz fun p : ℝ × State r × Control m => F p.1 p.2.1 p.2.2)
    (K : ℝ≥0) (hK : ∀ s u, LipschitzWith K (fun x => F s x u))
    (z : State r) (g : ℝ → State r → ℝ) (hg : Continuous fun p : ℝ × State r => g p.1 p.2) :
    ∃ (Z : Predictor (r+1) m) (x : Input m → ℝ → State r),
      (∀ u, x u 0 = z) ∧
      (∀ u T, MeasurableODE.Path (fun s y => F s y ((inputRep u).val s)) z T (x u)) ∧
      (∀ u t, Z.trajectory u t = Fin.cons t (x u t)) ∧
      (∀ u t, Z.readout (Z.trajectory u t) = g t (x u t)) := by
  choose x hx hs using fun u => MeasurableODE.exists_driven F reg.continuous K hK z u
  let tail (v : State (r+1)) : State r := fun j => v j.succ
  let field (v : State (r+1)) (u : Control m) : State (r+1) := Fin.cons 1 (F (v 0) (tail v) u)
  let X (u : Input m) (t : ℝ) : State (r+1) := Fin.cons t (x u t)
  let read (v : State (r+1)) := g (v 0) (tail v)
  have ht (v : State r) (t : ℝ) : tail (Fin.cons t v) = v := by
    ext i; simp [tail]
  have h0 := (LipschitzWith.eval (α:=fun _ : Fin (r+1) => ℝ) 0).locallyLipschitz
  have htail : LocallyLipschitz tail := tail_lip.locallyLipschitz
  have harg : LocallyLipschitz (fun p : State (r+1) × Control m => (p.1 0,tail p.1,p.2)) :=
    (h0.comp LipschitzWith.prod_fst.locallyLipschitz).prodMk
      ((htail.comp LipschitzWith.prod_fst.locallyLipschitz).prodMk LipschitzWith.prod_snd.locallyLipschitz)
  have hfield : LocallyLipschitz (fun p : State (r+1) × Control m => field p.1 p.2) := by
    apply locallyLipschitz_fin
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact LocallyLipschitz.const _
    · simpa [field] using (LipschitzWith.eval (α:=fun _ : Fin r => ℝ) j).locallyLipschitz.comp (reg.comp harg)
  have hread : Continuous read := hg.comp ((h0.prodMk htail).continuous)
  have hsol (u : Input m) : Solves field u (X u) := by
    intro T t hb
    let f (s : ℝ) := F s (x u s) ((inputRep u).val s)
    have hI : IntegrableOn f (Icc 0 t) := (intervalIntegrable_iff_integrableOn_Icc_of_le hb.1).1
      (hs u ⟨t,hb.1⟩).integrable
    have he (s : ℝ) : field (X u s) ((inputRep u).val s) = Fin.cons 1 (f s) := by
      simp only [field,X,ht,Fin.cons_zero]; rfl
    simp only [he]
    have hi (j : Fin (r+1)) : IntegrableOn (fun s => (Fin.cons (1:ℝ) (f s) : State (r+1)) j) (Icc 0 t) := by
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simpa using hI.eval j
    refine ⟨Integrable.of_eval hi,?_⟩
    ext j
    rw [Pi.add_apply,eval_integral hi]
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [X,Real.volume_real_Icc_of_le hb.1]
    · have h := congrFun ((hs u T).eqn t hb) i
      simp only [X,Fin.cons_succ, hx]
      change x u t i = (z + ∫ s in (0:ℝ)..t, f s) i at h
      simpa only [intervalIntegral.integral_of_le hb.1,← integral_Icc_eq_integral_Ioc,Pi.add_apply,
        eval_integral (fun j => hI.eval j)] using h
  let Z : Predictor (r+1) m :=
    ⟨field,hfield,Fin.cons 0 z,read,hread,X,fun u => by simp [X,hx],hsol⟩
  exact ⟨Z,x,hx,hs,fun _ _ => rfl,fun _ _ => by simp [Z,X,read,ht]⟩

end PredictiveMemory.Upper
