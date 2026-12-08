import PredictiveMemory.BExperimentPhysicalRegular

/-! Compact boundedness and linearity of the chronological four-fold
integral. Only times on the actual ordered simplex need agree. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped BigOperators Topology
namespace PredictiveMemory.CubicExperiment.PhaseGate
open BPhysical BPhysical.LeafError

abbrev Quad := ℝ × ℝ × ℝ × ℝ
def quad (F : BoxError) (z : Quad) := F z.1 z.2.1 z.2.2.1 z.2.2.2
def project (F : BoxError) : BoxError := fun a b c d => F (max a 0) (max b 0) (max c 0) (max d 0)
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem reg_at {F : BoxError} (hf : Regular (quad F)) {a b c d : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Regular (fun x => F (a x) (b x) (c x) (d x)) := hf.comp (ha.prodMk (hb.prodMk (hc.prodMk hd)))

theorem reg_write {F : BoxError} (hf : Regular (quad F)) {b c d : X → ℝ}
    (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Regular (fun x => write F (b x) (c x) (d x)) := by
  apply Regular.interval (f:=fun z : X × ℝ => F z.2 (b z.1) (c z.1) (d z.1)) continuous_const hb
  exact reg_at hf continuous_snd (hb.comp continuous_fst) (hc.comp continuous_fst) (hd.comp continuous_fst)

theorem reg_delay {F : BoxError} (hf : Regular (quad F)) {K : ℝ → ℝ} (hk : Continuous K) {c d : X → ℝ}
    (hc : Continuous c) (hd : Continuous d) : Regular (fun x => LeafError.delay K F (c x) (d x)) := by
  apply Regular.interval (f:=fun z : X × ℝ => K (c z.1-z.2)*write F z.2 (c z.1) (d z.1)) continuous_const hc
  exact (Regular.of_cont (hk.comp ((hc.comp continuous_fst).sub continuous_snd))).mul
    (reg_write hf continuous_snd (hc.comp continuous_fst) (hd.comp continuous_fst))

theorem reg_read {F : BoxError} (hf : Regular (quad F)) {K : ℝ → ℝ} (hk : Continuous K) {d : X → ℝ}
    (hd : Continuous d) : Regular (fun x => read K F (d x)) := by
  apply Regular.interval (f:=fun z : X × ℝ => LeafError.delay K F z.2 (d z.1)) continuous_const hd
  exact reg_delay hf hk continuous_snd (hd.comp continuous_fst)

theorem reg_through {F : BoxError} (hf : Regular (quad F)) {κ K : ℝ → ℝ} (hs : Continuous κ) (hk : Continuous K) (t : ℝ) :
    IntegrableThrough κ K F t := by
  refine ⟨fun tw rr tr _ _ _ _ => (reg_at hf continuous_id continuous_const continuous_const continuous_const).ii 0 tw,
    fun rr tr _ _ _ => ?_,fun tr _ _ => (reg_delay hf hk continuous_id continuous_const).ii 0 tr,?_⟩
  · exact ((Regular.of_cont (hk.comp (continuous_const.sub continuous_id))).mul (reg_write hf continuous_id continuous_const continuous_const)).ii 0 rr
  · exact ((Regular.of_cont (hs.comp (continuous_const.sub continuous_id))).mul (reg_read hf hk continuous_id)).ii 0 t

theorem value_congr (κ K : ℝ → ℝ) (F G : BoxError) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ a b c d, 0 ≤ a → a ≤ b → b ≤ c → c ≤ d → d ≤ t → F a b c d=G a b c d) :
    value κ K F t=value κ K G t := by
  unfold value LeafError.read LeafError.delay write
  apply intervalIntegral.integral_congr; intro d hd
  rw [uIcc_of_le ht] at hd
  apply congrArg (fun z => κ (t-d)*z)
  apply intervalIntegral.integral_congr; intro c hc
  rw [uIcc_of_le hd.1] at hc
  apply intervalIntegral.integral_congr; intro b hb
  rw [uIcc_of_le hc.1] at hb
  apply congrArg (fun z => K (c-b)*z)
  apply intervalIntegral.integral_congr; intro a ha
  rw [uIcc_of_le hb.1] at ha
  exact h a b c d ha.1 ha.2 hb.2 hc.2 hd.2

theorem value_project (κ K : ℝ → ℝ) (F : BoxError) {t : ℝ} (ht : 0 ≤ t) :
    value κ K (project F) t=value κ K F t :=
  value_congr κ K _ _ ht (fun _ _ _ _ h₀ h₁ h₂ h₃ _ => by
    simp only [project,max_eq_left h₀,max_eq_left (h₀.trans h₁),max_eq_left (h₀.trans (h₁.trans h₂)),max_eq_left (h₀.trans (h₁.trans (h₂.trans h₃)))])

theorem value_sub {F G : BoxError} {K κ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hF : IntegrableThrough κ K F t) (hG : IntegrableThrough κ K G t) :
    value κ K (fun a b c d => F a b c d-G a b c d) t=value κ K F t-value κ K G t := by
  unfold value
  rw [←intervalIntegral.integral_sub hF.value hG.value]
  apply intervalIntegral.integral_congr; intro d hd; rw [uIcc_of_le ht] at hd
  dsimp only
  rw [←mul_sub]; congr 1
  unfold LeafError.read
  rw [←intervalIntegral.integral_sub (hF.read d hd.1 hd.2) (hG.read d hd.1 hd.2)]
  apply intervalIntegral.integral_congr; intro c hc; rw [uIcc_of_le hd.1] at hc
  unfold LeafError.delay
  dsimp only
  rw [←intervalIntegral.integral_sub (hF.delay c d hc.1 hc.2 hd.2) (hG.delay c d hc.1 hc.2 hd.2)]
  apply intervalIntegral.integral_congr; intro b hb; rw [uIcc_of_le hc.1] at hb
  dsimp only
  rw [←mul_sub]; congr 1
  exact intervalIntegral.integral_sub (hF.write b c d hb.1 hb.2 hc.2 hd.2) (hG.write b c d hb.1 hb.2 hc.2 hd.2)

theorem value_sum {I : Type} [Fintype I] (F : I → BoxError) {K κ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hF : ∀ i, IntegrableThrough κ K (F i) t) :
    value κ K (fun a b c d => ∑ i,F i a b c d) t=∑ i,value κ K (F i) t := by
  unfold value
  rw [←intervalIntegral.integral_finset_sum (fun i _ => (hF i).value)]
  apply intervalIntegral.integral_congr; intro d hd; rw [uIcc_of_le ht] at hd
  dsimp only
  rw [←Finset.mul_sum]; congr 1
  unfold LeafError.read
  rw [←intervalIntegral.integral_finset_sum (fun i _ => (hF i).read d hd.1 hd.2)]
  apply intervalIntegral.integral_congr; intro c hc; rw [uIcc_of_le hd.1] at hc
  unfold LeafError.delay
  dsimp only
  rw [←intervalIntegral.integral_finset_sum (fun i _ => (hF i).delay c d hc.1 hc.2 hd.2)]
  apply intervalIntegral.integral_congr; intro b hb; rw [uIcc_of_le hc.1] at hb
  dsimp only
  rw [←Finset.mul_sum]; congr 1
  exact intervalIntegral.integral_finset_sum (fun i _ => (hF i).write b c d hb.1 hb.2 hc.2 hd.2)

theorem value_sum_regular {I : Type} [Fintype I] (F : I → BoxError) {K κ : ℝ → ℝ} (hk : Continuous K) (hs : Continuous κ)
    {t : ℝ} (ht : 0 ≤ t) (hF : ∀ i, Regular (quad (project (F i)))) :
    value κ K (fun a b c d => ∑ i,F i a b c d) t=∑ i,value κ K (F i) t := by
  rw [← value_project κ K _ ht]
  exact (value_sum (fun i => project (F i)) ht (fun i => reg_through (hF i) hs hk t)).trans
    (Finset.sum_congr rfl fun i _ => value_project κ K (F i) ht)

end PredictiveMemory.CubicExperiment.PhaseGate
