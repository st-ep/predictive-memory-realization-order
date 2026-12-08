import PredictiveMemory.BPhysicalBandSignals
import PredictiveMemory.BPhysicalBandWordSeries
import PredictiveMemory.BPhysicalHalfLaws

/-! A signed finite table of normalized eight-state row prefixes for a
complete finite-band word evaluated at a real pole and attenuation. -/
noncomputable section
open Set Real Finset MeasureTheory
namespace PredictiveMemory.BPhysical.BandForcing
open CubicExperiment MaskSpectrum ModeProducts DetectorSignals RateWords RootDetector ReturnGeometry ReturnWords

def installRow {p : ℕ} {R x : ℝ} (A : Budget p R) (hx : |x| ≤ R) (B : ℕ) {l z : ℝ}
    (hl : l ∈ Set.Icc 1 2) (hz : |z| ≤ aperture A.M) (mod : Bool → TubeFunction 4 (1/2)) : ReturnRow where
  rate := l
  rate_mem := hl
  filter := fun i => normalize A hx (decide (i=1)) B hz (by rw [abs_of_nonneg (zero_le_one.trans hl.1)]; exact hl.2)
  filter_rest := fun _ => normalized_at_rest .. 
  modulation := mod

theorem installedY {p : ℕ} {R x : ℝ} (A : Budget p R) (hx : |x| ≤ R) (B : ℕ) {l z : ℝ}
    (hl : l ∈ Set.Icc 1 2) (hz : |z| ≤ aperture A.M) (mod : Bool → TubeFunction 4 (1/2))
    (u : Input 1) {t : ℝ} (ht : 0 ≤ t) (b : Bool) :
    (installRow A hx B hl hz mod).state u t (if b then 3 else 2) = centeredY p x b B l u t z := by
  rw [filtered_signal,now,max_eq_right ht]
  cases b <;> change Bilinear.response l 0 (fun q => (raw ..).val (addresses u q)/8192) t = _
  all_goals
    simp_rw [raw_val]
    rw [Bilinear.response_duhamel,Bilinear.response_duhamel]
    congr 1
    apply intervalIntegral.integral_congr; intro q hq; rw [Set.uIcc_of_le ht] at hq
    simp only [now,max_eq_right hq.1]
    rfl

def tubeAtom (p : ℕ) (x : ℝ) (f : Bool) (m : Mode) : TubeFunction 4 (exp (frequencyCost 6*(frequency m:ℝ))) :=
  if f then centeredWave p x m else (addressWave m).first (by decide)

private theorem atom_val {p : ℕ} {R x : ℝ} (A : Budget p R) (hx : |x| ≤ R)
    (S : ℕ) {l z : ℝ} (hl : l ∈ Set.Icc 1 2) (hz : |z| ≤ aperture A.M)
    (mod : Bool → TubeFunction 4 (1/2)) (u : Input 1) {t : ℝ} (ht : 0 ≤ t) (f : Bool) (m : Mode) :
    (tubeAtom p x f m).val ((installRow A hx S hl hz mod).state u t) = realWave p x S l u f m t z := by
  cases f
  · change (addressWave m).val (fun i : Fin 2 => (installRow A hx S hl hz mod).state u t (i.castLE (by decide))) =
      scalarWave m (position u (now t)) (velocity u (now t))
    rw [now,max_eq_right ht,←addressWave_val]
    apply congrArg
    ext1 i; fin_cases i <;> rfl
  · change (centeredWave p x m).val ((installRow A hx S hl hz mod).state u t)=scalarWave m _ _
    rw [centeredWave_val]
    rw [show ((installRow A hx S hl hz mod).state u t 2) = _ from installedY A hx S hl hz mod u ht false,
      show ((installRow A hx S hl hz mod).state u t 3) = _ from installedY A hx S hl hz mod u ht true]
    simp [bandY,source,atom,position_zero,velocity_zero]

private def tubeProduct {n : ℕ} {J : Type*} [Fintype J] (B : J → ℝ) (f : (i : J) → TubeFunction n (B i)) :
    TubeFunction n (∏ i, B i) where
  val q := ∏ i, (f i).val q
  ext q := ∏ i, (f i).ext q
  holo := by
    classical
    have H (I : Finset J) : DifferentiableOn ℂ (fun q => ∏ i ∈ I,(f i).ext q) (tube n) := by
      induction I using Finset.induction_on with
      | empty => simpa only [prod_empty] using (differentiableOn_const (c:=(1:ℂ)) : DifferentiableOn ℂ (fun _ : Fin n → ℂ => (1:ℂ)) (tube n))
      | @insert j I hj hI => simpa only [prod_insert hj] using (f j).holo.mul hI
    exact H univ
  bound q hq := by rw [norm_prod]; exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => (f i).bound q hq)
  real_eq q hq := by simp [fun i => (f i).real_eq q hq]

def groupTube {K B : ℕ} (W : Word K B) (p : ℕ) (x : ℝ) (j : W.Index) :
    TubeFunction 4 (exp (frequencyCost 6*(RateWords.price W j:ℝ))) :=
  (tubeProduct (fun i => exp (frequencyCost 6*(frequency (W.mode j i):ℝ)))
    (fun i => tubeAtom p x (W.filtered j i) (W.mode j i))).widen (by
      rw [←Real.exp_sum,←mul_sum,←Nat.cast_sum]; rfl)

theorem group_val {p K B : ℕ} {R x : ℝ} (A : Budget p R) (hx : |x| ≤ R) (W : Word K B) (S : ℕ)
    {l z : ℝ} (hl : l ∈ Set.Icc 1 2) (hz : |z| ≤ aperture A.M) (mod : Bool → TubeFunction 4 (1/2))
    (u : Input 1) {t : ℝ} (ht : 0 ≤ t) (j : W.Index) :
    (groupTube W p x j).val ((installRow A hx S hl hz mod).state u t) =
      ∏ i, realWave p x S l u (W.filtered j i) (W.mode j i) t z := by
  change (∏ i,(tubeAtom p x (W.filtered j i) (W.mode j i)).val ((installRow A hx S hl hz mod).state u t))=_
  apply prod_congr rfl; intro i _; exact atom_val A hx S hl hz mod u ht _ _

def rawCost (K B d : ℕ) := (32768*((2*K:ℕ)+1:ℝ)*((d:ℝ)+1)*(2*d+1))^(2*K)*exp (frequencyCost 6*(B:ℝ))

theorem signed_rows {p K B : ℕ} {R x : ℝ} (A : Budget p R) (hx : |x| ≤ R) (W : Word K B) (S : ℕ)
    {l z : ℝ} (hl : l ∈ Set.Icc 1 2) (hz : |z| ≤ aperture A.M) {d : ℕ} (hd : 1 ≤ d) :
    ∃ P : ReturnRows.Table, P.mass ≤ rawCost K B d ∧ ∀ (u : Input 1) (a b : Bool → ℝ),
      (∀ i, 0 ≤ a i) → (∀ i, a i ≤ b i) → (∀ i, (b i-a i)^2 ≤ d) →
      |P.eval u a b - bandWord W p x S l u a b z| ≤
        (2*K:ℕ)*(1/2:ℝ)^d*((d:ℝ)+1)^(2*K) := by
  classical
  let n := Fintype.card W.Index
  let e : Fin n ≃ W.Index := (Fintype.equivFin W.Index).symm
  let C := fun i => exp (frequencyCost 6*(RateWords.price W (e i):ℝ))
  let ft := fun i => groupTube W p x (e i)
  obtain ⟨κ,fi,w,mod,hm,he⟩ := ReturnModulation.sampled_half hd (fun i => W.arm (e i)) C ft (fun _ => (exp_pos _).le)
  let P : ReturnRows.Table := ⟨κ,w,fun j => installRow A hx S hl hz (mod j)⟩
  refine ⟨P,hm.trans ?_,?_⟩
  · let cost := 32768*((2*K:ℕ)+1:ℝ)*((d:ℝ)+1)*(2*d+1)
    have costOne : 1 ≤ cost := by
      apply one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (by push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) K])) (by linarith only [Nat.cast_nonneg (α:=ℝ) d]))
      linarith only [Nat.cast_nonneg (α:=ℝ) d]
    have cpos (i : Fin n) : 1 ≤ C i := one_le_exp (mul_nonneg cost_pos (Nat.cast_nonneg _))
    calc
      _ ≤ ∏ i, cost*C i := by
        have wd (i) : 0 < ReturnModulation.width C i/2 := half_pos ((ReturnModulation.width_budget C (fun _ => (exp_pos _).le)).1 i).1
        apply prod_le_prod (fun i _ => div_nonneg (by positivity : 0 ≤ ((d:ℝ)+1)*(2*d+1)) (wd i).le)
        intro i _
        dsimp only [ReturnModulation.width]
        have hn : (n:ℝ)+1 ≤ ((2*K:ℕ):ℝ)+1 := by exact_mod_cast Nat.add_le_add_right W.size_le 1
        have cm : 1+C i ≤ 2*C i := by linarith only [cpos i]
        calc
          _ = (2*8192)*((n:ℝ)+1)*((d:ℝ)+1)*(2*d+1)*(1+C i) := by rw [div_div_eq_mul_div,div_inv_eq_mul]; ring
          _ ≤ (2*8192)*(((2*K:ℕ):ℝ)+1)*((d:ℝ)+1)*(2*d+1)*(2*C i) := by gcongr
          _ = _ := by dsimp [cost]; ring
      _ = cost^n*exp (frequencyCost 6*(∑ j, RateWords.price W j:ℕ)) := by
        rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,Equiv.prod_comp e (fun j => exp (frequencyCost 6*(RateWords.price W j:ℝ))),←Real.exp_sum,←mul_sum,←Nat.cast_sum]
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ costOne W.size_le)
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast W.freq_le) cost_pos)) (exp_pos _).le
        (pow_nonneg (zero_le_one.trans costOne) _)
  · intro u a b ha hb hsq
    let mod0 : Bool → TubeFunction 4 (1/2) := fun _ => (TubeFunction.zero 4).widen (by norm_num)
    let X := (installRow A hx S hl hz mod0).state u
    let g (j : W.Index) (t : ℝ) := ∏ i, realWave p x S l u (W.filtered j i) (W.mode j i) t z
    have cont (j) : Continuous (g j) := continuous_finset_prod _ fun _ _ => realWave_cont ..
    have eq (i : Fin n) (t : ℝ) (ht : 0 ≤ t) : (ft i).val (X t)=g (e i) t := group_val A hx W S hl hz mod0 u ht (e i)
    have integ (i : Fin n) (k : Bool) : IntervalIntegrable (fun t => (ft i).val (X t)) volume (a k) (b k) :=
      ((cont (e i)).intervalIntegrable ..).congr (by
        intro t ht
        rw [Set.uIoc_of_le (hb _)] at ht
        exact (eq i t ((ha k).trans ht.1.le)).symm)
    have int_eq (i : Fin n) (k : Bool) : (∫ t in a k..b k,(ft i).val (X t)) = ∫ t in a k..b k,g (e i) t := by
      apply intervalIntegral.integral_congr; intro t ht; rw [Set.uIcc_of_le (hb _)] at ht
      exact eq i t ((ha k).trans ht.1)
    have size (i : Fin n) : (∫ t in a (W.arm (e i))..b (W.arm (e i)),(ft i).val (X t))^2 ≤ d := by
      rw [int_eq]
      have G (t) : |g (e i) t| ≤ 1 := by dsimp only [g]; rw [Finset.abs_prod]; exact prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => realWave_abs ..)
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a (W.arm (e i))) (b:=b (W.arm (e i))) (C:=(1:ℝ)) (f:=g (e i)) (fun t _ => (Real.norm_eq_abs _).trans_le (G t))
      rw [Real.norm_eq_abs,one_mul,abs_of_nonneg (sub_nonneg.mpr (hb _))] at h
      simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (hsq _)
    have eall := he X a b integ size
    simp_rw [int_eq] at eall
    rw [Equiv.prod_comp e (fun j => ∫ t in a (W.arm j)..b (W.arm j),g j t)] at eall
    apply eall.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast W.size_le) (by positivity))
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) d]) W.size_le) (by positivity) (by positivity)

end PredictiveMemory.BPhysical.BandForcing
