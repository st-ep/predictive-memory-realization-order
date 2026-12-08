import PredictiveMemory.BPhysicalSignedSampling

/-! A single fixed real sampling array handles every collection of return
integrals simultaneously, including the factors on both spans. -/

noncomputable section
open Real Finset
namespace PredictiveMemory.BPhysical.SignedSampling

private theorem sum_get_map {α : Type*} (q : List α) (f : α → ℝ) :
    (q.map f).sum = ∑ i : Fin q.length, f (q.get i) := by
  induction q with
  | nil => simp
  | cons a q ih =>
    change _ = ∑ i : Fin (q.length+1), f ((a::q).get i)
    rw [Fin.sum_univ_succ]
    change f a + (q.map f).sum = f a + ∑ i : Fin q.length, f (q.get i)
    rw [ih]

private theorem expand {p : ℕ} {κ : Fin p → Type} [∀ i, Fintype (κ i)]
    (f : (i : Fin p) → κ i → ℝ) :
    (∏ i, ∑ j, f i j) = ∑ J : (i : Fin p) → κ i, ∏ i, f i (J i) := by
  classical
  simpa using prod_univ_sum (fun i => (univ : Finset (κ i))) f

private theorem product_error {p : ℕ} (A B : Fin p → ℝ) {E M : ℝ}
    (hE : 0 ≤ E) (hM : 1 ≤ M) (hf : ∀ i, |A i| ≤ M) (hg : ∀ i, |B i| ≤ M)
    (he : ∀ i, |A i - B i| ≤ E) :
    |(∏ i, A i) - ∏ i, B i| ≤ p*E*M^p := by
  classical
  suffices ∀ s : Finset (Fin p), |(∏ i ∈ s, A i) - ∏ i ∈ s, B i| ≤ s.card*E*M^s.card by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi]
    set P := ∏ j ∈ s, A j
    set Q := ∏ j ∈ s, B j
    have hP : |P| ≤ M^s.card := by
      rw [show |P| = ∏ j ∈ s, |A j| from Finset.abs_prod ..]
      simpa using Finset.prod_le_prod (s:=s) (fun j _ => abs_nonneg (A j)) (fun j _ => hf j)
    rw [show A i*P-B i*Q = (A i-B i)*P + B i*(P-Q) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,Nat.cast_add_one,pow_succ]
    have hfirst := mul_le_mul (he i) hP (abs_nonneg P) hE
    have hrest := mul_le_mul (hg i) ih (abs_nonneg (P-Q)) (by linarith)
    nlinarith only [hfirst,hrest,mul_le_mul_of_nonneg_left hM (mul_nonneg hE (pow_nonneg (show 0 ≤ M by linarith) s.card))]

/-- Uniform sum of exponentials for a product of span integrals. Each
sample uses one real modulation per factor, with both spans sampled
by the same choice `j`. The coefficient mass pays each reciprocal
`σ i` once. The observation spans and their input arrive after the array. -/
theorem exists_product {p d : ℕ} (hd : 1 ≤ d) (σ : Fin p → ℝ)
    (hσ : ∀ i, 0 < σ i) (hσ' : ∀ i, σ i ≤ 1) :
    ∃ (κ : Type) (_ : Fintype κ) (w : κ → ℝ) (y : κ → Fin p → ℝ),
      (∀ j i, |y j i| ≤ 1) ∧ (∑ j, |w j|) ≤ ∏ i, (((d:ℝ)+1)*(2*d+1)/σ i) ∧
      ∀ I : Fin p → ℝ, (∀ i, (I i)^2 ≤ d) →
        |(∑ j, w j * exp (∑ i, σ i * y j i * I i)) - ∏ i, I i| ≤
          p*(1/2:ℝ)^d*((d:ℝ)+1)^p := by
  classical
  choose q hn hw he using fun i => exists_sampling_bounded hd (hσ i) (hσ' i)
  let κ := (i : Fin p) → Fin (q i).length
  let w : κ → ℝ := fun j => ∏ i, ((q i).get (j i)).1
  let y : κ → Fin p → ℝ := fun j i => ((q i).get (j i)).2
  refine ⟨κ,inferInstance,w,y,fun j i => hn i _ (List.get_mem ..),?_,?_⟩
  · have hm (i : Fin p) : (∑ j : Fin (q i).length, |((q i).get j).1|) = mass (q i) :=
      (sum_get_map (q i) (fun a => |a.1|)).symm
    change (∑ j : κ, |∏ i, ((q i).get (j i)).1|) ≤ _
    simp_rw [Finset.abs_prod]
    change (∑ j : (i : Fin p) → Fin (q i).length, ∏ i, |((q i).get (j i)).1|) ≤ _
    rw [← expand (fun i (j : Fin (q i).length) => |((q i).get j).1|)]
    simp_rw [hm]
    exact Finset.prod_le_prod (fun i _ => by
      simp only [mass]
      exact List.sum_nonneg fun a ha => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha; positivity)
      (fun i _ => hw i)
  · intro I hI
    have e (i : Fin p) := he i (I i) (hI i)
    let E := (1/2:ℝ)^d
    have hE : 0 ≤ E := by positivity
    have hE' : E ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    let A := fun i => eval (q i) (σ i * I i)
    have heval : (∑ j : κ, w j * exp (∑ i, σ i * y j i * I i)) = ∏ i, A i := by
      symm
      simp only [A,eval,sum_get_map]
      rw [expand]
      apply sum_congr rfl
      intro j _
      dsimp only [w,y]
      rw [Real.exp_sum,← Finset.prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      congr 2
      ring
    rw [heval]
    apply product_error A I hE (by linarith [Nat.cast_nonneg (α:=ℝ) d]) _ _ e
    · intro i
      have habs : |I i| ≤ d := by
        have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
        by_contra! h
        have hlarge : 1 < |I i| := hd'.trans_lt h
        nlinarith [hI i,sq_abs (I i),mul_nonneg (abs_nonneg (I i)) (sub_nonneg.mpr hlarge.le)]
      have ha := abs_add_le (A i - I i) (I i)
      rw [sub_add_cancel] at ha
      linarith [e i]
    · intro i
      nlinarith [sq_abs (I i), hI i, sq_nonneg (|I i|-1/2)]

end PredictiveMemory.BPhysical.SignedSampling
