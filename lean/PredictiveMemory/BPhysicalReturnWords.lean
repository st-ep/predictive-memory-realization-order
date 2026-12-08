import PredictiveMemory.BPhysicalFourierBudget

/-! A fixed finite collection of trigonometric words for the product of the
two exact return tests. Each word retains a single joint frequency budget
and a single choice of filters throughout both arms. -/
noncomputable section
open Set Real Finset MeasureTheory
namespace PredictiveMemory.BPhysical.ReturnWords
open CubicExperiment MaskSpectrum ModeProducts DetectorSignals

structure Word (K B : ℕ) where
  Index : Type
  [finite : Fintype Index]
  arm : Index → Bool
  slots : Index → ℕ
  mode : (j : Index) → Fin (slots j) → Mode
  filtered : (j : Index) → Fin (slots j) → Bool
  size_le : Fintype.card Index ≤ 2*K
  slots_le : ∑ j, slots j ≤ 4*K
  freq_le : ∑ j, ∑ i, frequency (mode j i) ≤ B

attribute [instance] Word.finite

def Word.eval {K B : ℕ} (W : Word K B) (p : ℕ) (x : ℝ) (u : Input 1) (l r : Bool → ℝ) :=
  ∏ j, ∫ t in l (W.arm j)..r (W.arm j), ∏ i, trueWave p x u (W.filtered j i) (W.mode j i) t

structure Batch (K B : ℕ) where
  Terms : Type
  [finite : Fintype Terms]
  w : Terms → ℝ
  term : Terms → Word K B

attribute [instance] Batch.finite

def Batch.mass {K B : ℕ} (V : Batch K B) := ∑ i, |V.w i|
def Batch.eval {K B : ℕ} (V : Batch K B) (p : ℕ) (x : ℝ) (u : Input 1) (l r : Bool → ℝ) :=
  ∑ i, V.w i*(V.term i).eval p x u l r

abbrev P (K : ℕ) := (TestExpansion.polynomial K).Terms × (TestExpansion.polynomial K).Terms
abbrev J {K : ℕ} (i : P K) := Fin ((TestExpansion.polynomial K).length i.1) ⊕ Fin ((TestExpansion.polynomial K).length i.2)
def arm {K : ℕ} {i : P K} : J i → Bool := Sum.elim (fun _ => false) (fun _ => true)
def deg {K : ℕ} (i : P K) : J i → ℕ := Sum.elim ((TestExpansion.polynomial K).degree i.1) ((TestExpansion.polynomial K).degree i.2)
def slots {K : ℕ} (i : P K) (j : J i) := deg i j+1
def pick {K : ℕ} (i : P K) (j : J i) (m : Fin (slots i j)) := decide (m.val ≠ 0)
def price {K : ℕ} (i : P K) := (TestExpansion.polynomial K).weight i.1*(TestExpansion.polynomial K).weight i.2

private theorem sizeJ {K : ℕ} (i : P K) : Fintype.card (J i) ≤ 2*K := by
  simp only [J,Fintype.card_sum,Fintype.card_fin]
  have h₁ := (TestExpansion.polynomial K).length_le i.1
  have h₂ := (TestExpansion.polynomial K).length_le i.2
  omega

private theorem sizeSlots {K : ℕ} (i : P K) : (∑ j, slots i j) ≤ 4*K := by
  simp only [slots,sum_add_distrib,Fintype.sum_sum_type,deg,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,smul_eq_mul,mul_one]
  have h₁ := (TestExpansion.polynomial K).sum_le i.1
  have h₂ := (TestExpansion.polynomial K).sum_le i.2
  have h₃ := sizeJ i
  omega

private theorem pricing (K : ℕ) : (∑ i : P K, |price i|) = ((K:ℝ)+1)^2 := by
  have E := TestExpansion.polynomial K
  unfold price
  simp only [abs_mul,Fintype.sum_prod_type,←mul_sum,←sum_mul,(TestExpansion.polynomial K).mass]
  ring

private def finiteTuples {K : ℕ} (B : ℕ) (i : P K) : Finset (Tuple B (J i) (slots i)) := by
  classical
  exact univ.filter fun z => frequencySum z ≤ B

private def word {K B : ℕ} (i : P K) (z : ↥(finiteTuples B i)) : Word K B := {
  Index := J i
  arm := arm
  slots := slots i
  mode := fun j q => (z.val j q).val
  filtered := pick i
  size_le := sizeJ i
  slots_le := sizeSlots i
  freq_le := by
    have m := z.property
    change z.val ∈ univ.filter (fun zz => frequencySum zz ≤ B) at m
    exact (mem_filter.mp m).2 }

def batch (p : ℕ) (x : ℝ) (K B : ℕ) : Batch K B := {
  Terms := (i : P K) × ↥(finiteTuples B i)
  w := fun j => price j.1 * coefficient (weights p x (pick j.1)) j.2.val
  term := fun j => word j.1 j.2 }

theorem batch_mass {p : ℕ} {R x : ℝ} (A : Budget p R) (hx : |x| ≤ R) (K B : ℕ) :
    (batch p x K B).mass ≤ ((K:ℝ)+1)^2 * A.M^(4*K) := by
  classical
  let q (i : P K) := weights p x (pick i)
  have hp := Gevrey.Family.order_one p
  have hpos := zero_le_one.trans A.M_ge
  have h (i : P K) : (∑ z ∈ finiteTuples B i, |coefficient (q i) z|) ≤ A.M^(4*K) := by
    calc
      _ ≤ ∑ z, |coefficient (q i) z| := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
      _ ≤ ∑ z, |coefficient (q i) z| * WeightedSeries.weight A.c (Gevrey.order p)⁻¹ (frequencySum z) :=
        sum_le_sum (fun z _ => le_mul_of_one_le_right (abs_nonneg _) (WeightedSeries.weight_ge_one A.c_pos.le ..))
      _ ≤ A.M^(∑ j, slots i j) := tuple_mass (q i) A.c_pos.le (inv_pos.mpr (zero_lt_one.trans_le hp))
        (inv_le_one_of_one_le₀ hp) (fun _ _ => A.finite_weight hx _ B)
      _ ≤ _ := pow_le_pow_right₀ A.M_ge (sizeSlots i)
  unfold Batch.mass batch
  rw [Fintype.sum_sigma,←pricing,sum_mul]
  apply sum_le_sum
  intro i _
  simp only [abs_mul,←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [Finset.sum_coe_sort (finiteTuples B i) (fun z => |coefficient (q i) z|)]
  exact h i

private def moments {K : ℕ} (i : P K) (p : ℕ) (x : ℝ) (u : Input 1) (l r : Bool → ℝ) :=
  ∏ j : J i, ∫ t in l (arm j)..r (arm j), ∏ n : Fin (slots i j), trueAtom p x u (pick i j n) t

private theorem both {K : ℕ} (p : ℕ) (x : ℝ) (u : Input 1) (l r : Bool → ℝ) :
    returnTest K ((RootDetector.build p x).moment u (RootDetector.density p x) (RootDetector.velocityGate p) (l false) (r false))*
    returnTest K ((RootDetector.build p x).moment u (RootDetector.density p x) (RootDetector.velocityGate p) (l true) (r true)) =
      ∑ i : P K, price i * moments i p x u l r := by
  rw [TestExpansion.pair]
  apply sum_congr rfl
  intro i _
  congr 1
  unfold moments
  rw [Fintype.prod_sum_type]
  simp_rw [moment_product]
  rfl

theorem batch_error {p : ℕ} {R x : ℝ} (A : Budget p R) (hx : |x| ≤ R) (T : ℝ) (B : ℕ)
    (u : Input 1) (l r : Bool → ℝ) {D : ℝ} (hD : 1 ≤ D)
    (hl : ∀ i, 0 ≤ l i) (hr : ∀ i, l i ≤ r i) (hd : ∀ i, r i-l i ≤ D) :
    let K := RootDetector.capacity T
    |(batch p x K B).eval p x u l r - RootDetector.test p x T u (l false) (r false)*
      RootDetector.test p x T u (l true) (r true)| ≤
        ((K:ℝ)+1)^2*((4*K:ℕ)+1:ℝ)*exp (-A.c*(B:ℝ)^(Gevrey.order p)⁻¹)*D^(2*K)*A.M^(4*K) := by
  classical
  let K := RootDetector.capacity T
  dsimp only
  let q (i : P K) := weights p x (pick i)
  let value (i : P K) (z : Tuple B (J i) (slots i)) :=
    waveProduct (fun j n => trueWave p x u (pick i j n)) (fun j => l (arm j)) (fun j => r (arm j)) z
  let synth (i : P K) := ∑ z ∈ finiteTuples B i, coefficient (q i) z * value i z
  have eq : (batch p x K B).eval p x u l r = ∑ i : P K, price i * synth i := by
    unfold Batch.eval batch
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro i _
    dsimp only [synth]; rw [mul_sum]
    rw [←Finset.sum_coe_sort (finiteTuples B i) (fun z => price i*(coefficient (q i) z * value i z))]
    apply sum_congr rfl
    intro z _
    change (price i*coefficient (q i) z.val)*value i z.val=_
    ring
  have approx (i : P K) :
      |synth i-moments i p x u l r| ≤ ((4*K:ℕ)+1:ℝ)*exp (-A.c*(B:ℝ)^(Gevrey.order p)⁻¹)*D^(2*K)*A.M^(4*K) := by
    rw [abs_sub_comm]
    apply (truncate (B:=B) A hx u (pick i) (fun j => l (arm j)) (fun j => r (arm j))
      (zero_le_one.trans hD) (fun j => hl _) (fun j => hr _) (fun j => hd _)).trans
    have hM := zero_le_one.trans A.M_ge
    gcongr <;> first | positivity | exact sizeSlots i | exact sizeJ i | exact hD | exact A.M_ge
  change |(batch p x K B).eval p x u l r - _| ≤ _
  rw [eq,RootDetector.test,RootDetector.test,both,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  simp_rw [←mul_sub,abs_mul]
  rw [←pricing]
  calc
    _ ≤ ∑ i : P K, |price i| * (((4*K:ℕ)+1:ℝ)*exp (-A.c*(B:ℝ)^(Gevrey.order p)⁻¹)*D^(2*K)*A.M^(4*K)) :=
      sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (approx i) (abs_nonneg _))
    _ = _ := by rw [←sum_mul]; ring

end PredictiveMemory.BPhysical.ReturnWords
