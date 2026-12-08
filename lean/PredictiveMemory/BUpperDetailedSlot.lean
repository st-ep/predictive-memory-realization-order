import PredictiveMemory.BUpperWordPredictor
import PredictiveMemory.BUpperRecorderCopies

/-! Addressed detailed rows of the actual predictor compared against the
ideal integrals of its own feedback, on complete and partial cells. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

def scalarClip (R y : ℝ) := max (min y R) (-R)
theorem scalarClip_lip (R : ℝ) : LipschitzWith 1 (scalarClip R) := (LipschitzWith.id.min_const R).max_const (-R)
theorem scalarClip_fix {R y : ℝ} (hR : 1 ≤ R) (hy : |y| ≤ 1) : scalarClip R y = y := by
  have h := abs_le.mp (hy.trans hR)
  simp [scalarClip,min_eq_left h.2,max_eq_left h.1]

/-- A feedback moment on actual chord weights has modulus at most one,
including during transients when the test vector need not represent a history. -/
theorem feedback_moment_bound {n m D : ℕ} {P : Ensemble n m} {T : ℝ≥0} {a b : Past m T} {δ : ℝ}
    (lib : ChordLibrary P δ a b) (feature : Fin D → Fin lib.N → ℝ) (hf : ∀ k i, |feature k i| ≤ 1)
    (z : State lib.J) (k : Fin D) : |momentTable feature (lib.weights z) k| ≤ 1 := by
  rw [momentTable_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc ∑ i, |feature k i*lib.weights z i| ≤ ∑ i, lib.weights z i := by
         apply Finset.sum_le_sum
         intro i _
         rw [abs_mul,abs_of_nonneg (lib.nonneg z i)]
         simpa using mul_le_mul_of_nonneg_right (hf k i) (lib.nonneg z i)
       _ = 1 := lib.probability z

def detailAddress {q B D : ℕ} (j : DetailSlot B) (d : Fin D) (w : WordAddress q) : Fin (registerCount q B D) :=
  registerAddress (.inr (.inl (j,d,w)))

private def detailValue {q B D : ℕ} (j : DetailSlot B) (k : Fin D) (M : ℝ → ℝ)
    (X : ℝ → State (registerCount q B D)) (w : List (Fin 3)) (t : ℝ) : ℝ :=
  match w with
  | [] => M t
  | i::v => if hv : (i::v).length ≤ q then X t (detailAddress j k (encodeWord (i::v) hv)) else 0

theorem onCell_coord {r : ℕ} {X F : ℝ → State r} {a b : ℝ} (i : Fin r) (h : Upper.OnCell X F a b) :
    Upper.OnCell (fun s => X s i) (fun s => F s i) a b := by
  let L := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin r => ℝ) i
  refine ⟨L.continuous.comp_continuousOn h.continuousOn,⟨L.integrable_comp h.integrable.1,L.integrable_comp h.integrable.2⟩,fun t ht => ?_⟩
  change L (X t) = L (X a)+∫ s in a..t, L (F s)
  rw [h.eqn t ht,map_add,L.intervalIntegral_comp_comm (h.integrable.mono_set (by
    rw [uIcc_of_le ht.1,uIcc_of_le (ht.1.trans ht.2)]; exact Icc_subset_Icc_right ht.2))]

/-- An active detailed slot on an arbitrary nonnegative cell of duration at most
one. The proof projects the concrete vector path onto its addressed word row.
Feedback is read from that same vector at the integration time. -/
theorem detailed_slot_error {q B D h : ℕ} {R : ℝ} (hR : 1 ≤ R) (phase : ℝ → Control h)
    (gate decay : Control h → State (registerCount q B D))
    (mom : Control h × State (registerCount q B D) → State D)
    (summary : Control h × State (registerCount q B D) → State (registerCount q B D))
    (u : Input 1) (X : ℝ → State (registerCount q B D)) {z₀ : State (registerCount q B D)} {T : ℝ≥0}
    (hx : MeasurableODE.Path (fun s x => recorderVelocity phase R (wordForcing gate mom summary) decay s x ((inputRep u).val s)) z₀ T X)
    (j : DetailSlot B) (k : Fin D) {a d e κ : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hd' : d ≤ 1) (hT : a+d ≤ T)
    (he : 0 ≤ e) (hκ : 0 ≤ κ) (χ : ℝ → ℝ) (hc : Continuous χ) (hχ : ∀ s, |χ s| ≤ 1)
    (hstrip : (∫ s in a..(a+d), |1-χ s|) ≤ κ) (M : ℝ → ℝ)
    (hM : ∀ s t, IntervalIntegrable M volume s t) (hb : ∀ s ∈ Icc a (a+d), |M s| ≤ 1)
    (hsrc : ∀ s ∈ Icc a (a+d), M s = mom (phase s,clipRegister R (X s)) k)
    (hactive : ∀ i w (hw : (i::w).length ≤ q) s, s ∈ Icc a (a+d) →
      let l := detailAddress j k (encodeWord (i::w) hw)
      gate (phase s) l = χ s ∧ decay (phase s) l = 0)
    (hinit : ∀ i w (hw : (i::w).length ≤ q), |X a (detailAddress j k (encodeWord (i::w) hw))| ≤ e)
    (i : Fin 3) (w : List (Fin 3)) (hw : (i::w).length ≤ q) (t : ℝ) (ht : t ∈ Icc a (a+d)) :
    |X t (detailAddress j k (encodeWord (i::w) hw))-wordMoment (inputRep u) M a (i::w) t| ≤
      (i::w).length*(e+κ) := by
  let Z := detailValue j k M X
  have hz := Upper.onCell_of_path hx ha (le_add_of_nonneg_right hd) hT
  have hrecord (b : Fin 3) (v : List (Fin 3)) (hv : v.length < q) (s : ℝ) (hs : s ∈ Icc a (a+d)) :
      IntervalIntegrable (fun y => χ y*(signedLetter b ((inputRep u).val y)*scalarClip R (Z v y))) volume a s ∧
      Z (b::v) s = Z (b::v) a + ∫ y in a..s, χ y*(signedLetter b ((inputRep u).val y)*scalarClip R (Z v y)) := by
    have hl : (b::v).length ≤ q := hv
    let l := detailAddress j k (encodeWord (b::v) hl)
    have hh := (onCell_coord l hz).congr_field (g:=fun y => χ y*(signedLetter b ((inputRep u).val y)*scalarClip R (Z v y)))
      (le_add_of_nonneg_right hd) (by
      intro y hy
      obtain ⟨hgate,hdec⟩ := hactive b v hl y hy
      change gate (phase y) l * signedLetter (registerLetter (registerAddress.symm l)) ((inputRep u).val y) * _ - decay (phase y) l * _ = _
      rw [hgate,hdec,zero_mul,sub_zero]
      simp only [l,detailAddress,Equiv.symm_apply_apply,registerLetter,addressLetter_cons,registerSource,parentAddress_cons]
      cases v with
      | nil => simp [encodeWord,wordAddress,RegisterSource.eval,Z,detailValue,← hsrc y hy,scalarClip_fix hR (hb y hy),mul_assoc]
      | cons f v =>
        have hlen : (f::v).length ≤ q := hv.le
        have hne : wordAddress (f::v) ≠ 0 := by simp [wordAddress]
        simp [encodeWord,hne,RegisterSource.eval,clipRegister,Z,detailValue,show v.length<q from hlen,detailAddress,scalarClip,mul_assoc])
    refine ⟨hh.integrable.mono_set (by rw [uIcc_of_le hs.1,uIcc_of_le (le_add_of_nonneg_right hd)]; exact Icc_subset_Icc_right hs.2),?_⟩
    simpa only [Z,detailValue,dif_pos hl,l] using hh.eqn s hs
  have herr := partial_word_error (inputRep u) M χ Z (scalarClip R) (scalarClip_lip R) (fun _ => scalarClip_fix hR)
    hd hd' he hκ hc hχ hstrip hM hb q (fun _ _ => rfl)
    (fun b v hv => by simpa only [Z,detailValue,dif_pos (show (b::v).length ≤ q from hv)] using hinit b v hv) hrecord (i::w) hw t ht
  simpa only [Z,detailValue,dif_pos hw] using herr

end PredictiveMemory.Cubic
