import PredictiveMemory.CubicLabelIntegral

/-! Width of all the spatial labels of one arm on a box of short windows.
The center seen by a label depends on the actual times of its two parent
labels. Only its own coordinate is integrated in the single-label estimate. -/

noncomputable section
open MeasureTheory Set Real
open scoped BigOperators
namespace PredictiveMemory.CubicExperiment.ScoreDesign

variable {k S : ℕ}
private abbrev Index (k : ℕ) := Fin (2*k+1)

theorem level_le (q : Index k) : q.val / 2 ≤ k := by omega

/-- Spatial center for the finest spatial factor at a label. -/
def lastCenter (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (q : Index k)
    (x : ArmTimes k) : ℝ :=
  if q.val < 2 then D.center l 0 q
  else let j := q.val/2-1
       position u (atLabel x (2*j)) + velocity u (atLabel x (2*j)) -
         velocity u (atLabel x (2*j+1)) + (D.center l (j+1) q - D.marker l j)

theorem lastCenter_past (D : ScoreDesign k S) (u : Input 1) (l : Fin S)
    (q : Index k) (x y : ArmTimes k) (h : ∀ i < q, x i = y i) :
    D.lastCenter u l q x = D.lastCenter u l q y := by
  unfold lastCenter
  split_ifs with hq
  · rfl
  · have he (a : ℕ) (ha : a < q.val) : atLabel x a = atLabel y a := by
      apply h
      change a % (2*k+1) < q.val
      rw [Nat.mod_eq_of_lt (ha.trans q.isLt)]
      exact ha
    simp only [he _ (by omega : 2*(q.val/2-1) < q.val),
      he _ (by omega : 2*(q.val/2-1)+1 < q.val)]

def lastGate (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lane : ℝ)
    (q : Index k) (x : ArmTimes k) : ℝ :=
  D.bell ((position u (x q)-D.lastCenter u l q x)/D.width (q.val/2)) *
    D.bell ((velocity u (x q)-lane)/D.velocityWidth)

theorem lastGate_meas (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lane : ℝ)
    (q : Index k) : Measurable (D.lastGate u l lane q) := by
  have hp : Continuous (position u) := continuous_iff_continuousAt.mpr (fun t => (position_hasDerivAt u t).continuousAt)
  have hv := velocity_continuous u
  have hB := D.bell_cont
  unfold lastGate lastCenter atLabel
  split_ifs <;> fun_prop

theorem lastGate_prefix (D : ScoreDesign k S) (u : Input 1) (l : Fin S)
    (lane : ℝ) (q : Index k) (x y : ArmTimes k) (h : ∀ i ≤ q, x i = y i) :
    D.lastGate u l lane q x = D.lastGate u l lane q y := by
  unfold lastGate
  rw [h q le_rfl, D.lastCenter_past u l q x y (fun i hi => h i hi.le)]

theorem lastGate_range (D : ScoreDesign k S) (u : Input 1) (l : Fin S)
    (lane : ℝ) (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1) (q : Index k) (x : ArmTimes k) :
    D.lastGate u l lane q x ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (hB _).1 (hB _).1, mul_le_one₀ (hB _).2 (hB _).1 (hB _).2⟩

theorem lastGate_mass (D : ScoreDesign k S) (u : Input 1) (l : Fin S)
    (q : Index k) (x : ArmTimes k) {a b lane c band tail : ℝ}
    (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1) (hI : Integrable D.bell)
    (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 < c) (htail : 0 ≤ tail)
    (hwindow : c ≤ 2*(lane-band-2*(b-a)))
    (hoff : ∀ z, band < |z-lane| → D.bell ((z-lane)/D.velocityWidth) ≤ tail) :
    (∫ t in Ioc a b, D.lastGate u l lane q (Function.update x q t)) ≤
      (D.width (q.val/2)/c)*(∫ z, D.bell z)+(b-a)*tail := by
  have same (t) : D.lastCenter u l q (Function.update x q t) = D.lastCenter u l q x :=
    D.lastCenter_past u l q _ _ (fun i hi => Function.update_of_ne hi.ne _ _)
  simp only [lastGate,Function.update_self,same]
  rw [← intervalIntegral.integral_of_le hab]
  exact address_gated_bell u D.bell (fun z => D.bell ((z-lane)/D.velocityWidth))
    D.bell_cont hI (fun z => (hB z).1) (fun z => (hB z).2) ha hab _
    lane (D.width_pos _ (level_le q)) hc htail hwindow
    (D.bell_cont.comp (by fun_prop)) (fun z => (hB _).2) hoff

/-- The product bound for any assignment of the label times to windows,
including assignments in which children precede parents in physical time. -/
theorem lastGate_box (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lo hi : Index k → ℝ)
    {lane c band tail : ℝ} (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1) (hI : Integrable D.bell)
    (ha : ∀ i, 0 ≤ lo i) (hab : ∀ i, lo i ≤ hi i) (hc : 0 < c) (htail : 0 ≤ tail)
    (hw : ∀ i, c ≤ 2*(lane-band-2*(hi i-lo i)))
    (hoff : ∀ z, band < |z-lane| → D.bell ((z-lane)/D.velocityWidth) ≤ tail) :
    (∫ x in pi univ (fun i => Ioc (lo i) (hi i)), ∏ q, D.lastGate u l lane q x) ≤
      ∏ q, (D.width (q.val/2)/c*(∫ z, D.bell z)+(hi q-lo q)*tail) := by
  change (∫ x, _ ∂(Measure.pi (fun _ : Index k => (volume : Measure ℝ))).restrict _) ≤ _
  rw [Measure.restrict_pi_pi]
  apply label_product_integral_le _ _ _ (D.lastGate_meas u l lane) (D.lastGate_range u l lane hB)
    (D.lastGate_prefix u l lane)
  · intro i x
    exact D.lastGate_mass u l i x hB hI (ha i) (hab i) hc htail (hw i) hoff
  · intro i
    exact add_nonneg (mul_nonneg (div_nonneg (D.width_pos _ (level_le i)).le hc.le)
      (integral_nonneg (fun z => (hB z).1))) (mul_nonneg (sub_nonneg.mpr (hab i)) htail)

private theorem product_le_selected {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, f i ∈ Icc (0:ℝ) 1) (j : ι) : ∏ i, f i ≤ f j := by
  classical
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  exact mul_le_of_le_one_left (hf j).1 (Finset.prod_le_one (fun i _ => (hf i).1) (fun i _ => (hf i).2))

/-- Dropping all coarser spatial factors leaves precisely the finest gate.
The flow factor at nonterminals costs at most two. -/
theorem abs_label_le_lastGate (D : ScoreDesign k S) (u : Input 1) (l : Fin S)
    (lane : ℝ) (q : Index k) (x : ArmTimes k) (hx : 0 ≤ x q)
    (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1) :
    |D.label u l lane x q| ≤ 2 * D.lastGate u l lane q x := by
  let root := D.bell ((position u (x q)-D.center l 0 q)/D.width 0)
  let vgate := D.bell ((velocity u (x q)-lane)/D.velocityWidth)
  let f := fun j : Fin k => if 2*(j.val+1) ≤ q.val then
      D.bell ((position u (x q) - (position u (atLabel x (2*j.val))+
        velocity u (atLabel x (2*j.val))-velocity u (atLabel x (2*j.val+1))) -
        (D.center l (j.val+1) q-D.marker l j.val))/D.width (j.val+1))
    else 1
  have hf (i) : f i ∈ Icc (0:ℝ) 1 := by
    dsimp only [f]
    split_ifs
    · exact hB _
    · exact ⟨zero_le_one,le_rfl⟩
  have hr : root ∈ Icc (0:ℝ) 1 := hB _
  have hv : vgate ∈ Icc (0:ℝ) 1 := hB _
  have hm : |if q.val < 2*k then 2*velocity u (x q) else 1| ≤ 2 := by
    split_ifs
    · obtain ⟨a,b⟩ := address_bounds u hx
      unfold velocity
      rw [abs_le] at a b ⊢
      constructor <;> linarith [a.1,a.2,b.1,b.2]
    · norm_num
  change |root * vgate * (∏ i, f i) * _| ≤ _
  rw [abs_mul,abs_of_nonneg (mul_nonneg (mul_nonneg hr.1 hv.1) (Finset.prod_nonneg fun i _ => (hf i).1))]
  apply (mul_le_mul_of_nonneg_left hm (mul_nonneg (mul_nonneg hr.1 hv.1)
    (Finset.prod_nonneg fun i _ => (hf i).1))).trans
  rw [mul_comm _ (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  by_cases small : q.val < 2
  · have hz : q.val/2 = 0 := by omega
    unfold lastGate lastCenter
    simp only [if_pos small,hz]
    exact mul_le_of_le_one_right (mul_nonneg hr.1 hv.1)
      (Finset.prod_le_one (fun i _ => (hf i).1) (fun i _ => (hf i).2))
  · let j : Fin k := ⟨q.val/2-1,by have := level_le q; omega⟩
    have hj : j.val + 1 = q.val/2 := by dsimp [j]; omega
    have hhit : 2*(j.val+1) ≤ q.val := by omega
    have hs : D.lastGate u l lane q x = f j * vgate := by
      unfold lastGate lastCenter
      simp only [if_neg small,f,if_pos hhit]
      congr 2
      rw [hj]
      congr 1
      dsimp [j]
      ring
    rw [hs]
    calc root * vgate * ∏ i, f i = (root * ∏ i, f i)*vgate := by ring
         _ ≤ f j * vgate := mul_le_mul_of_nonneg_right
           ((mul_le_of_le_one_left (Finset.prod_nonneg fun i _ => (hf i).1) hr.2).trans
             (product_le_selected _ hf j)) hv.1

/-- Absolute spatial mass of all (2k+1) actual labels on independently
assigned time windows. -/
theorem labels_box (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lo hi : Index k → ℝ)
    {lane c band tail : ℝ} (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1) (hI : Integrable D.bell)
    (ha : ∀ i, 0 ≤ lo i) (hab : ∀ i, lo i ≤ hi i) (hc : 0 < c) (htail : 0 ≤ tail)
    (hw : ∀ i, c ≤ 2*(lane-band-2*(hi i-lo i)))
    (hoff : ∀ z, band < |z-lane| → D.bell ((z-lane)/D.velocityWidth) ≤ tail) :
    (∫ x in pi univ (fun i => Ioc (lo i) (hi i)), |∏ q, D.label u l lane x q|) ≤
      2^(2*k+1) * ∏ q, (D.width (q.val/2)/c*(∫ z, D.bell z)+(hi q-lo q)*tail) := by
  let box := pi univ (fun i => Ioc (lo i) (hi i))
  have hb : MeasurableSet box := MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)
  have hsub : box ⊆ Icc lo hi := by
    intro x hx
    exact ⟨fun i => (hx i (mem_univ _)).1.le,fun i => (hx i (mem_univ _)).2⟩
  have nonG (q x) := (D.lastGate_range u l lane hB q x).1
  have prod_le (x) (hx : x ∈ box) : |∏ q, D.label u l lane x q| ≤ 2^(2*k+1)*∏ q, D.lastGate u l lane q x := by
    rw [Finset.abs_prod]
    calc _ ≤ ∏ q, 2*D.lastGate u l lane q x :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun q _ =>
              D.abs_label_le_lastGate u l lane q x ((ha q).trans ((hsub hx).1 q)) hB)
         _ = _ := by simp [Finset.prod_mul_distrib]
  have one (x) : ∏ q, D.lastGate u l lane q x ≤ 1 :=
    Finset.prod_le_one (fun i _ => nonG i x) (fun i _ => (D.lastGate_range u l lane hB i x).2)
  have fin : volume box ≠ ⊤ := ((measure_mono hsub).trans_lt isCompact_Icc.measure_lt_top).ne
  have ig : IntegrableOn (fun x => 2^(2*k+1)*∏ q, D.lastGate u l lane q x) box := by
    apply Integrable.mono' (integrableOn_const (C := (2:ℝ)^(2*k+1)) fin)
      ((measurable_const.mul (Finset.measurable_prod _ fun q _ => D.lastGate_meas u l lane q)).aestronglyMeasurable)
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => nonG i x))]
    exact mul_le_of_le_one_right (by positivity) (one x)
  have il : IntegrableOn (fun x => |∏ q, D.label u l lane x q|) box :=
    ((continuous_finset_prod _ (fun q _ => D.cont_label u l lane q)).abs.integrableOn_Icc).mono_set hsub
  calc _ ≤ ∫ x in box, 2^(2*k+1)*∏ q, D.lastGate u l lane q x :=
          setIntegral_mono_on il ig hb prod_le
       _ ≤ _ := by
         rw [integral_const_mul]
         exact mul_le_mul_of_nonneg_left (D.lastGate_box u l lo hi hB hI ha hab hc htail hw hoff) (by positivity)

end PredictiveMemory.CubicExperiment.ScoreDesign
