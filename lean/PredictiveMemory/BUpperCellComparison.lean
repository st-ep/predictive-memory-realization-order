import PredictiveMemory.BUpperCoarseRemainder

/-! Error in a true/coarse physical cell difference after replacing both
order-q remainders. The common terminal test may contain any later cells. -/
noncomputable section
open Set MeasureTheory Finset Metric
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

theorem PulseBank.query_zero (A : PulseBank) (w : List (Fin 2)) (τ : Observation 1) :
    A.query w (fun _ => 0) τ = 0 := by
  induction w with
  | nil => rfl
  | cons j w ih => simp [query,ih]

theorem jointTest_bound {n : ℕ} (P : Ensemble n 1) (x : Fin P.population → Control n) (τ : Observation 1) :
    |jointTest P x τ| ≤ 20 := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i, P.weight i * 20 := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul,abs_of_pos (P.weight_pos i)]
          apply mul_le_mul_of_nonneg_left _ (P.weight_pos i).le
          exact Upper.normalized_bound (P.unit i).readout_holo
            ((P.unit i).invariant _ _ τ.2 (by rw [NormalizedUnit.initial]; exact (x i).2) ((P.unit i).solves _ _ _ _))
    _ = _ := by rw [←Finset.sum_mul,P.weight_sum,one_mul]

theorem jointWord_bound {n q : ℕ} {A : PulseBank} {δ : ℝ} (rule : PhysicalWordRule n q A δ)
    (P : Ensemble n 1) (x : Fin P.population → Control n) (τ : Observation 1)
    (g : Fin P.population → Upper.CState n → ℂ)
    (hg : ∀ i, DifferentiableOn ℂ (g i) (ball (Upper.complexify (x i).val) (pulseRange n)))
    (hb : ∀ i z, z ∈ ball (Upper.complexify (x i).val) (pulseRange n) → ‖g i z‖ ≤ 20)
    (hreal : ∀ i (z : Control n), dist z.val (x i).val < pulseRange n →
      g i (Upper.complexify z.val) = (unitTest (P.unit i) z τ : ℂ))
    (w : List (Fin 2)) (hw : w.length ≤ q) : |jointWord P g w x| ≤ δ + 20*A.mass w := by
  have e := measured_word_estimate (N:=1) (E:=0) rule P x x τ g hg hb hreal (fun i => by simpa using (div_pos (pulseRange_pos n) (by norm_num : (0:ℝ)<8)).le)
    w hw (fun _ => 1) (fun _ => jointTest P x) (by simp) (by simp) (by simp)
  simp only [Fin.sum_univ_one,one_mul,mul_zero,add_zero] at e
  have d := A.query_distance w τ (jointTest P x) (fun _ => 0) (E:=20) (by simpa only [sub_zero] using jointTest_bound P x)
  rw [A.query_zero,sub_zero] at d
  rw [mul_comm (20:ℝ)]
  have tr := abs_sub_le (jointWord P g w x) (A.query w (jointTest P x) τ) 0
  simp only [sub_zero] at tr
  exact tr.trans (add_le_add e d)

theorem branchSum_sub (f g : List (Fin 3) → ℝ) (k : ℕ) (p : List (Fin 3)) :
    branchSum (fun w => f w-g w) k p = branchSum f k p - branchSum g k p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => simp only [branchSum,ih,Finset.sum_sub_distrib]

def trueWordCorrection {n N : ℕ} (A : PulseBank) (P : Ensemble n 1)
    (z : Fin N → Fin P.population → Control n) (decoded : List (Fin 3) → State N) (τ : Observation 1) (w : List (Fin 3)) : ℝ :=
  wordSign w * atomRead (decoded w) (fun i => A.query (physicalWord w) (jointTest P (z i)) τ)

def coarseWordCorrection {n N : ℕ} (A : PulseBank) (P : Ensemble n 1) (z : Fin N → Fin P.population → Control n)
    (decoded : State N) (v : Input 1) (T : ℝ≥0) (τ : Observation 1) (w : List (Fin 3)) : ℝ :=
  wordSign w * wordMoment (inputRep v) (coarseProbe A P z decoded v T (physicalWord w) τ) 0 w T

/-- If a selected coarse waveform matches the lower word rows, its physical
response plus the actual two reconstructed remainders estimates the true
physical response. The initial state is the true cell entry on both sides. -/
theorem corrected_cell {n q N : ℕ} {A : PulseBank} {δ E D W σ : ℝ}
    (rule : PhysicalWordRule n q A δ) (hδ : 0 ≤ δ) (hE : 0 ≤ E) (hD : 0 ≤ D) (hσ : 0 ≤ σ)
    (hq : 0 < q) (hW : ∀ w : List (Fin 2), w.length ≤ q → A.mass w ≤ W)
    (P : Ensemble n 1) (x : Fin P.population → Control n) (u v : Input 1)
    (T : ℝ≥0) (hshort : 40*(T:ℝ) ≤ pulseRange n/8) (τ : Observation 1)
    (z : Fin N → Fin P.population → Control n) (μ : ℝ → State N)
    (hμ : ∀ i s t, IntervalIntegrable (fun r => μ r i) volume s t)
    (hp : ∀ s ∈ Icc (0:ℝ) T, (∀ i, 0 ≤ μ s i) ∧ ∑ i, μ s i=1)
    (hd : ∀ s ∈ Ico (0:ℝ) T, ∀ i, 0 < μ s i → ∀ ξ, |jointTest P (cellState P x u T s) ξ - jointTest P (z i) ξ| ≤ E)
    (p p₀ : State N) (hn : ∀ i, 0 ≤ p i) (hs : ∑ i, p i=1)
    (hstart : ∀ i, 0 < p i → ∀ ξ, |jointTest P x ξ - jointTest P (z i) ξ| ≤ E)
    (hdec : ∀ ξ, |atomRead p (fun i => jointTest P (z i) ξ) - atomRead p₀ (fun i => jointTest P (z i) ξ)| ≤ D)
    (decoded : List (Fin 3) → State N) (hdetail : ∀ w : List (Fin 3), w.length=q → ∀ ξ,
      |atomRead (integratedAtoms (inputRep u) μ 0 w T) (fun i => jointTest P (z i) ξ) -
        atomRead (decoded w) (fun i => jointTest P (z i) ξ)| ≤ 2*δ*(∑ i, integratedAtoms (inputRep u) μ 0 w T i)+σ)
    (hlow : ∀ w : List (Fin 3), w.length<q →
      |wordMoment (inputRep u) (fun _ => 1) 0 w T - wordMoment (inputRep v) (fun _ => 1) 0 w T| ≤ σ) :
    |(jointTest P (cellState P x u T T) τ - jointTest P (cellState P x v T T) τ) -
      branchSum (fun w => trueWordCorrection A P z decoded τ w - coarseWordCorrection A P z p₀ v T τ w) q []| ≤
      (∑ k ∈ range q, (3:ℝ)^k * ((δ+20*W)*σ)) +
      3^q*((T:ℝ)^q*((δ+W*E) + (δ+W*(E+D)) + W*(2*δ))+W*σ) := by
  obtain ⟨g,hg,hb,hreal,hexp⟩ := joint_physical_expansion P x τ
  let lo := fun (b : Input 1) w => wordSign w*jointWord P g (physicalWord w) x * wordMoment (inputRep b) (fun _ => 1) 0 w T
  let rem := fun (b : Input 1) w => wordMoment (inputRep b) (fun s => wordSign w*jointWord P g (physicalWord w) (cellState P x b T s)) 0 w T
  let F := trueWordCorrection A P z decoded τ
  let G := coarseWordCorrection A P z p₀ v T τ
  have hlow' (k : ℕ) (hk : k < q) : |branchSum (lo u) k []-branchSum (lo v) k []| ≤ 3^k*((δ+20*W)*σ) := by
    apply branchSum_distance
    intro w hw
    have hl : w.length < q := by simpa using hw.trans_lt (by simpa using hk)
    have hl' : (physicalWord w).length ≤ q := by simpa [physicalWord] using hl.le
    dsimp only [lo]
    rw [←mul_sub,abs_mul,abs_mul,abs_wordSign,one_mul]
    apply mul_le_mul _ (hlow w hl) (abs_nonneg _) (by linarith only [hδ,A.mass_nonneg (physicalWord w),hW _ hl'])
    exact (jointWord_bound rule P x τ g hg hb hreal _ hl').trans (by linarith only [hW _ hl'])
  have Hlow : |(∑ k ∈ range q, branchSum (lo u) k []) - ∑ k ∈ range q, branchSum (lo v) k []| ≤
      ∑ k ∈ range q, (3:ℝ)^k*((δ+20*W)*σ) := by
    rw [←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k hk => hlow' k (mem_range.mp hk))
  let R := (T:ℝ)^q*((δ+W*E) + (δ+W*(E+D)) + W*(2*δ))+W*σ
  have Hrem : |branchSum (fun w => rem u w-rem v w) q [] - branchSum (fun w => F w-G w) q []| ≤ 3^q*R := by
    apply branchSum_distance
    intro w hw
    have hlen : w.length=q := by simpa using hw
    have hl : (physicalWord w).length ≤ q := by simp [physicalWord,hlen]
    have hnw : w ≠ [] := by intro e; simp [e] at hlen; omega
    let W' := A.mass (physicalWord w)
    have hle : W' ≤ W := hW _ hl
    have hW' : 0 ≤ W' := A.mass_nonneg _
    let V := (T:ℝ)^q
    have hV : 0 ≤ V := pow_nonneg T.2 _
    have hm := integratedAtoms_mass (inputRep u) μ hμ T.2 (a:=0) (by simpa using fun s (hh : s ∈ Icc (0:ℝ) T) => (hp s hh).2) w T (by simp)
    rw [hlen] at hm
    have Htrue := decoded_word_remainder rule hδ hE P x (cellState P x u T) τ g hg hb hreal (inputRep u) μ
      (fun i => jointTest P (z i)) hμ T.2 (fun s _ i => (cellState_speed P x u T s i).trans hshort)
      (by simpa using fun s (hs : s ∈ Ico (0:ℝ) T) => hp s (Ico_subset_Icc_self hs)) (by simpa using hd)
      w hlen.le hnw T (by simp) (jointWord_path_continuous P x u T hshort g hg hb (physicalWord w)).intervalIntegrable
      (decoded w) (hdetail w hlen)
    have Hcoarse := coarse_word_remainder rule hδ hE hD P x τ g hg hb hreal v T hshort w hlen.le hnw T
      (right_mem_Icc.mpr T.2) z p p₀ hn hs hstart hdec
    rw [hlen] at Htrue Hcoarse
    change |rem u w-F w| ≤ V*(δ+W'*E)+W'*(2*δ*(∑ i, integratedAtoms (inputRep u) μ 0 w T i)+σ) at Htrue
    change |rem v w-G w| ≤ V*(δ+W'*(E+D)) at Hcoarse
    change (∑ i, integratedAtoms (inputRep u) μ 0 w T i) ≤ V at hm
    rw [show rem u w - rem v w - (F w-G w) = (rem u w-F w)-(rem v w-G w) by ring]
    apply (abs_sub ..).trans ((add_le_add Htrue Hcoarse).trans _)
    have hcharge := mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*δ)) σ) hW'
    change _ ≤ V*((δ+W*E) + (δ+W*(E+D)) + W*(2*δ))+W*σ
    nlinarith only [hcharge,mul_le_mul_of_nonneg_right hle (mul_nonneg hV hE),mul_le_mul_of_nonneg_right hle (mul_nonneg hV (add_nonneg hE hD)),
      mul_le_mul_of_nonneg_right hle (mul_nonneg hV (by positivity : 0 ≤ 2*δ)),mul_le_mul_of_nonneg_right hle hσ]
  rw [branchSum_sub] at Hrem
  change |(_-_) - branchSum (fun w => F w-G w) q []| ≤ _
  rw [hexp u T hshort q T (right_mem_Icc.mpr T.2),hexp v T hshort q T (right_mem_Icc.mpr T.2)]
  change |(_ + branchSum (rem u) q [] - (_ + branchSum (rem v) q [])) - _| ≤ _
  rw [show ∀ a b c d e : ℝ, (a+b-(c+d))-e = (a-c)+(b-d-e) by intros; ring]
  exact (abs_add_le ..).trans (add_le_add Hlow Hrem)

end PredictiveMemory.Cubic
