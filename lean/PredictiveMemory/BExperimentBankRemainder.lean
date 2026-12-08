import PredictiveMemory.BExperimentBankRegion

/-! A signed bound for every tuple outside the off-diagonal rectangles.
This includes startup and guard times, other passages, unsupported spatial
labels, unequal event orders and tuples spanning different moving cycles. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped NNReal BigOperators
namespace PredictiveMemory.CubicExperiment.Calendar.Schedule
open Replay ScoreDesign
variable {k S J : ℕ} {D : ScoreDesign k S}

def rawTail (k : ℕ) (δ : ℝ) := 100*((2:ℝ)^(2*k+1))^2*δ

def badArm (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lane δ : ℝ) (x : ArmTimes k) :=
  1 < atLabel x (2*k)-atLabel x 0 ∨ ∃ q, D.lastGate u l lane q x ≤ δ

structure TailKernels (D : ScoreDesign k S) (T δ : ℝ) : Prop where
  tail_nonneg : 0 ≤ δ
  bell : ∀ z, D.bell z ∈ Icc (0:ℝ) 1
  space : ∀ z, T ≤ |z| → D.bell z ≤ δ
  velocity : ∀ r z, 1/1000 ≤ |z-lane r| → D.bell ((z-lane r)/D.velocityWidth) ≤ δ
  span : ∀ z, 0 ≤ z → |D.span z| ≤ 1
  long : ∀ z, 1 < z → |D.span z| ≤ δ
  delay : ∀ z, 0 ≤ z → D.delay z ∈ Icc (0:ℝ) 1
  smoothing : ∀ z, 0 ≤ z → D.smoothing z ∈ Icc (0:ℝ) 1

theorem TailKernels.bad_bound {T δ : ℝ} (h : TailKernels D T δ) (u : Input 1) (l : Fin S) (t : ℝ)
    {x : Times k} (hx : x ∈ domain k t) (hb : badArm D u l (4/100) δ x.1 ∨ badArm D u l (5/100) δ x.2) :
    |D.integrand u l t x| ≤ rawTail k δ := by
  let A := (2:ℝ)^(2*k+1)
  obtain ⟨h0,hWR,hRt,ord⟩ := hx
  have W : 0 ≤ atLabel x.1 (2*k)-atLabel x.1 0 := sub_nonneg.mpr ((ord 0).1.1.trans (ord 0).1.2)
  have R : 0 ≤ atLabel x.2 (2*k)-atLabel x.2 0 := sub_nonneg.mpr ((ord 0).2.1.trans (ord 0).2.2)
  have hW (q) := h0.trans (ord q).1.1
  have R0 := h0.trans (((ord 0).1.1.trans (ord 0).1.2).trans hWR)
  have hR (q) := R0.trans (ord q).2.1
  have hsize (x : ArmTimes k) (v : ℝ) (hp : ∀ q, 0 ≤ x q) (hs : 0 ≤ atLabel x (2*k)-atLabel x 0) :
      |D.arm u l v x| ≤ A := by
    simpa only [mul_one] using D.arm_tail u l v x hp h.bell zero_le_one (h.span _ hs) (Or.inl (h.span _ hs))
  have small (x : ArmTimes k) (v : ℝ) (hp : ∀ q, 0 ≤ x q) (hs : 0 ≤ atLabel x (2*k)-atLabel x 0)
      (hb : badArm D u l v δ x) : |D.arm u l v x| ≤ A*δ :=
    D.arm_tail u l v x hp h.bell h.tail_nonneg (h.span _ hs) (hb.imp (h.long _) id)
  have pair : |D.arm u l (4/100) x.1| * |D.arm u l (5/100) x.2| ≤ A^2*δ := by
    rcases hb with hb|hb
    · exact (mul_le_mul (small _ _ hW W hb) (hsize _ _ hR R) (abs_nonneg _) (mul_nonneg (by positivity [show 0 ≤ A by dsimp [A]; positivity]) h.tail_nonneg)).trans_eq (by ring)
    · exact (mul_le_mul (hsize _ _ hW W) (small _ _ hR R hb) (abs_nonneg _) (by dsimp [A]; positivity)).trans_eq (by ring)
  have K := h.delay _ (sub_nonneg.mpr hWR)
  have Z := h.smoothing _ (sub_nonneg.mpr hRt)
  have h₁ : |D.delay (atLabel x.2 0-atLabel x.1 (2*k))| ≤ 1 := (abs_of_nonneg K.1).symm ▸ K.2
  have h₂ : |D.smoothing (t-atLabel x.2 (2*k))| ≤ 1 := (abs_of_nonneg Z.1).symm ▸ Z.2
  have marks := mul_le_mul (abs_mark u (atLabel x.1 (2*k)) (hW _)) (abs_mark u (atLabel x.2 (2*k)) (hR _))
    (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 10)
  have kernels := mul_le_mul h₁ h₂ (abs_nonneg _) zero_le_one
  have all := mul_le_mul (mul_le_mul pair kernels (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg (sq_nonneg _) h.tail_nonneg)) marks
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity [h.tail_nonneg])
  simp only [integrand,kernelProduct,abs_mul,rawTail]
  dsimp [A] at all; linarith only [all]

def noMismatch (g : Schedule D J) (R : ℕ) (x : Times k) := ∀ (b e : Fin R) (i j : Fin J),
    x ∈ g.region b i e j → b=e ∧ i=j

def signed (side : Bool) (z : ℝ) := if side then z else -z

theorem signed_le_abs (side : Bool) (z : ℝ) : -|z| ≤ signed side z := by
  cases side <;> simp [signed,neg_abs_le,le_abs_self]

/-- The true physical marks on all candidate slots may be tested at once.
The exceptional set is null in the full product of event-time coordinates. -/
theorem all_terminal_marks (g : Schedule D J) (ps : List (WriteSphere (J*S/4))) (side : Bool) :
    ∀ᵐ x : Times k, ∀ (b : Fin ps.length) (i : Fin J) (read : Bool),
      let y := if read then x.2 else x.1
      y ∈ within k (g.start b i read) → terminalMark (g.input ps side) (atLabel y (2*k))=
        (localPass D g.margin (lane read) (fun l => bins ps side read b (finProdFinEquiv (i,l)))).acceleration (atLabel y (2*k)-g.start b i read) := by
  apply ae_all_iff.mpr; intro b
  apply ae_all_iff.mpr; intro i
  apply ae_all_iff.mpr; intro read
  have h := g.slot_mark ps side read b i
  have hv := (Measure.quasiMeasurePreserving_eval (fun _ : Fin (2*k+1) => (volume : Measure ℝ)) (Fin.last (2*k))).tendsto_ae h
  cases read with
  | false =>
    have hh := (Measure.quasiMeasurePreserving_fst (μ:=volume) (ν:=volume (α:=ArmTimes k))).tendsto_ae hv
    filter_upwards [hh] with x hx
    dsimp only
    intro hm
    rw [atLabel_last]; exact hx ((within_iff ..).mp hm _)
  | true =>
    have hh := (Measure.quasiMeasurePreserving_snd (μ:=volume (α:=ArmTimes k)) (ν:=volume)).tendsto_ae hv
    filter_upwards [hh] with x hx
    dsimp only
    intro hm
    rw [atLabel_last]; exact hx ((within_iff ..).mp hm _)

theorem away_from_mismatch (g : Schedule D J) (ps : List (WriteSphere (J*S/4))) (hR : 0 < ps.length)
    (side : Bool) (l : Fin S) {δ : ℝ} (hk : TailKernels D g.margin δ) :
    let t := ps.length*blockLength J g.P g.H
    ∀ᵐ x : Times k, x ∈ domain k t → g.noMismatch ps.length x →
      -rawTail k δ ≤ signed side (D.integrand (g.input ps side) l t x) := by
  let u := g.input ps side
  let t := ps.length*blockLength J g.P g.H
  filter_upwards [g.all_terminal_marks ps side] with x hm hx hmatch
  by_cases hb : badArm D u l (4/100) δ x.1 ∨ badArm D u l (5/100) δ x.2
  · exact (neg_le_neg (hk.bad_bound u l t hx hb)).trans (signed_le_abs ..)
  have hw : ¬ badArm D u l (4/100) δ x.1 := fun h => hb (Or.inl h)
  have hr : ¬ badArm D u l (5/100) δ x.2 := fun h => hb (Or.inr h)
  obtain ⟨h0,hwr,hend,ord⟩ := hx
  have wi := (ord 0).1.1.trans (ord 0).1.2
  have ri := (ord 0).2.1.trans (ord 0).2.2
  have wg (q) : δ < D.lastGate u l (lane false) q x.1 := lt_of_not_ge (fun h => hw (Or.inr ⟨q,h⟩))
  have rg (q) : δ < D.lastGate u l (lane true) q x.2 := lt_of_not_ge (fun h => hr (Or.inr ⟨q,h⟩))
  obtain ⟨b,i,bi⟩ := g.arm_location ps hR side false l x.1 hk.bell hk.space (hk.velocity false) (wg 0)
    ⟨h0,wi.trans (hwr.trans (ri.trans hend))⟩ (le_of_not_gt (fun h => hw (Or.inl h))) (fun i => (ord i).1)
  obtain ⟨e,j,ej⟩ := g.arm_location ps hR side true l x.2 hk.bell hk.space (hk.velocity true) (rg 0)
    ⟨h0.trans (wi.trans hwr),ri.trans hend⟩ (le_of_not_gt (fun h => hr (Or.inl h))) (fun i => (ord i).2)
  obtain ⟨rfl,rfl⟩ := hmatch b e i j ⟨bi,ej⟩
  obtain ⟨aw,aw0,aw'⟩ := g.arm_sign ps side false l b i hk.bell hk.space (hk.velocity false) wg bi (hm b i false bi)
  obtain ⟨ar,ar0,ar'⟩ := g.arm_sign ps side true l b i hk.bell hk.space (hk.velocity true) rg ej (hm b i true ej)
  have hdelay := (hk.delay _ (sub_nonneg.mpr hwr)).1
  have hsmooth := (hk.smoothing _ (sub_nonneg.mpr hend)).1
  have hnon : 0 ≤ (aw*ar)*(D.delay (atLabel x.2 0-atLabel x.1 (2*k))*D.smoothing (t-atLabel x.2 (2*k))) :=
    mul_nonneg (mul_nonneg aw0 ar0) (mul_nonneg hdelay hsmooth)
  let V := entries (chosen ps b) (finProdFinEquiv (i,l))
  let K := (aw*ar)*(D.delay (atLabel x.2 0-atLabel x.1 (2*k))*D.smoothing (t-atLabel x.2 (2*k)))
  have he : D.integrand u l t x=K*(bins ps side false b (finProdFinEquiv (i,l))*sign V) := by
    calc _ = (D.arm u l (lane false) x.1*terminalMark u (atLabel x.1 (2*k)))*
                (D.arm u l (lane true) x.2*terminalMark u (atLabel x.2 (2*k)))*
                (D.delay (atLabel x.2 0-atLabel x.1 (2*k))*D.smoothing (t-atLabel x.2 (2*k))) := by
                  unfold integrand kernelProduct lane; simp only [Bool.false_eq_true,if_false,if_true]; ring
         _ = _ := by rw [aw',ar']; simp only [K,bins,V,if_true,Bool.false_eq_true,if_false]; ring
  have hgood : 0 ≤ signed side (D.integrand u l t x) := by
    rw [he]
    have vp : 0 ≤ V*sign V := by rw [mul_comm]; exact sign_mul_nonneg V
    cases side
    · simp only [signed,bins,Bool.false_eq_true,if_false,entries_neg,Pi.neg_apply,neg_mul,mul_neg,neg_neg]
      exact mul_nonneg hnon vp
    · exact mul_nonneg hnon vp
  exact (neg_nonpos.mpr (show 0 ≤ rawTail k δ by unfold rawTail; positivity [hk.tail_nonneg])).trans hgood

end PredictiveMemory.CubicExperiment.Calendar.Schedule
