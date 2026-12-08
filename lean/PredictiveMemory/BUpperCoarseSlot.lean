import PredictiveMemory.BUpperDetailedSlot
import PredictiveMemory.BUpperCoarsePrograms

/-! Coarse word data extracted from the concrete clocked predictor, including
partial cells and the program weights selected from those same registers. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

def coarseAddress {q B D : ℕ} (j : CoarseSlot B) (w : WordAddress q) : Fin (registerCount q B D) :=
  registerAddress (.inl (j,w))

def coarseValue {q B D : ℕ} (j : CoarseSlot B)
    (x : State (registerCount q B D)) (w : List (Fin 3)) : ℝ :=
  match w with
  | [] => 1
  | i::v => if hv : (i::v).length ≤ q then x (coarseAddress j (encodeWord (i::v) hv)) else 0

/-- The coarse readout is always a fixed coordinate projection or the constant one. -/
def coarseRegisterView {q B D : ℕ} (j : CoarseSlot B) (x : State (registerCount q B D)) : State (4^q) :=
  fun k => coarseValue j x (decodeAddress q k.val)

theorem coarseRegisterView_regular {q B D : ℕ} (j : CoarseSlot B) :
    LocallyLipschitz (coarseRegisterView (q:=q) (D:=D) j) := by
  apply locallyLipschitz_fin
  intro k
  simp only [coarseRegisterView]
  cases v : decodeAddress q k.val with
  | nil => exact LocallyLipschitz.const _
  | cons i w =>
    have hh : (i::w).length ≤ q := v ▸ decodeAddress_length q k.val
    simp only [coarseValue,dif_pos hh]
    exact (LipschitzWith.eval _).locallyLipschitz

/-- An active coarse slot on an arbitrary nonnegative cell of duration at most
one. The proof projects the concrete vector path onto its addressed word row.
The first level has the constant entry value one. -/
theorem coarse_slot_error {q B D h : ℕ} {R : ℝ} (hR : 1 ≤ R) (phase : ℝ → Control h)
    (gate decay : Control h → State (registerCount q B D))
    (mom : Control h × State (registerCount q B D) → State D)
    (summary : Control h × State (registerCount q B D) → State (registerCount q B D))
    (u : Input 1) (X : ℝ → State (registerCount q B D)) {z₀ : State (registerCount q B D)} {T : ℝ≥0}
    (hx : MeasurableODE.Path (fun s x => recorderVelocity phase R (wordForcing gate mom summary) decay s x ((inputRep u).val s)) z₀ T X)
    (j : CoarseSlot B) {a d e κ : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hd' : d ≤ 1) (hT : a+d ≤ T)
    (he : 0 ≤ e) (hκ : 0 ≤ κ) (χ : ℝ → ℝ) (hc : Continuous χ) (hχ : ∀ s, |χ s| ≤ 1)
    (hstrip : (∫ s in a..(a+d), |1-χ s|) ≤ κ)
    (hactive : ∀ i w (hw : (i::w).length ≤ q) s, s ∈ Icc a (a+d) →
      let l := coarseAddress (D:=D) j (encodeWord (i::w) hw)
      gate (phase s) l = χ s ∧ decay (phase s) l = 0)
    (hinit : ∀ i w (hw : (i::w).length ≤ q), |X a (coarseAddress j (encodeWord (i::w) hw))| ≤ e)
    (i : Fin 3) (w : List (Fin 3)) (hw : (i::w).length ≤ q) (t : ℝ) (ht : t ∈ Icc a (a+d)) :
    |X t (coarseAddress j (encodeWord (i::w) hw))-wordMoment (inputRep u) (fun _ => 1) a (i::w) t| ≤
      (i::w).length*(e+κ) := by
  let Z := fun w t => coarseValue j (X t) w
  have hz := Upper.onCell_of_path hx ha (le_add_of_nonneg_right hd) hT
  have hrecord (b : Fin 3) (v : List (Fin 3)) (hv : v.length < q) (s : ℝ) (hs : s ∈ Icc a (a+d)) :
      IntervalIntegrable (fun y => χ y*(signedLetter b ((inputRep u).val y)*scalarClip R (Z v y))) volume a s ∧
      Z (b::v) s = Z (b::v) a + ∫ y in a..s, χ y*(signedLetter b ((inputRep u).val y)*scalarClip R (Z v y)) := by
    have hl : (b::v).length ≤ q := hv
    let l := coarseAddress (D:=D) j (encodeWord (b::v) hl)
    have hh := (onCell_coord l hz).congr_field (g:=fun y => χ y*(signedLetter b ((inputRep u).val y)*scalarClip R (Z v y)))
      (le_add_of_nonneg_right hd) (by
      intro y hy
      obtain ⟨hgate,hdec⟩ := hactive b v hl y hy
      change gate (phase y) l * signedLetter (registerLetter (registerAddress.symm l)) ((inputRep u).val y) * _ - decay (phase y) l * _ = _
      rw [hgate,hdec,zero_mul,sub_zero]
      simp only [l,coarseAddress,Equiv.symm_apply_apply,registerLetter,addressLetter_cons,registerSource,parentAddress_cons]
      have hpos : (encodeWord (b::v) hl).val ≠ 0 := by simp [encodeWord,wordAddress]
      simp only [if_neg hpos]
      cases v with
      | nil => simp [encodeWord,wordAddress,RegisterSource.eval,Z,coarseValue,scalarClip_fix hR (by norm_num : |(1:ℝ)| ≤ 1)]
      | cons f v =>
        have hlen : (f::v).length ≤ q := hv.le
        have hne : wordAddress (f::v) ≠ 0 := by simp [wordAddress]
        simp [encodeWord,hne,RegisterSource.eval,clipRegister,Z,coarseValue,show v.length<q from hlen,coarseAddress,scalarClip,mul_assoc])
    refine ⟨hh.integrable.mono_set (by rw [uIcc_of_le hs.1,uIcc_of_le (le_add_of_nonneg_right hd)]; exact Icc_subset_Icc_right hs.2),?_⟩
    simpa only [Z,coarseValue,dif_pos hl,l] using hh.eqn s hs
  have herr := partial_word_error (inputRep u) (fun _ => 1) χ Z (scalarClip R) (scalarClip_lip R) (fun _ => scalarClip_fix hR)
    hd hd' he hκ hc hχ hstrip (fun _ _ => intervalIntegrable_const) (by simp) q (fun _ _ => rfl)
    (fun b v hv => by simpa only [Z,coarseValue,dif_pos (show (b::v).length ≤ q from hv)] using hinit b v hv) hrecord (i::w) hw t ht
  simpa only [Z,coarseValue,dif_pos hw] using herr



/-- The closed-loop program law reads a coarse slot of the actual vector. For
fixed degree and requested tolerance, one dimension-independent entry precision
works for all slots, clocks, populations and measurable inputs. -/
theorem coarse_slot_programs (q : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ (N : ℕ) (program : Fin N → RawInput 1) (weight : ℝ × State (4^q) → State N),
    LocallyLipschitz weight ∧ (∀ y i, 0 ≤ weight y i) ∧ (∀ y, ∑ i, weight y i = 1) ∧
    ∀ {B D : ℕ} (j : CoarseSlot B) (u : RawInput 1) (a h : ℝ), h ∈ Icc (0:ℝ) 1 →
      ∀ x : State (registerCount q B D),
      (∀ i v (hv : (i::v).length ≤ q),
        |x (coarseAddress j (encodeWord (i::v) hv)) - wordMoment u (fun _ => 1) a (i::v) (h+a)|
           ≤ (i::v).length * σ) →
      ∀ i, 0 < weight (h,coarseRegisterView j x) i → ∀ w : List (Fin 3), 0 < w.length → w.length ≤ q →
        |h^w.length * wordMoment (program i) (fun _ => 1) 0 w 1 - wordMoment u (fun _ => 1) a w (h+a)| ≤ τ := by
  obtain ⟨e,he,N,p,v,hr,hn,hp,hacc⟩ := partial_coarse_programs q hτ
  let σ := e / ((q:ℝ)+1)
  have hσ : 0 < σ := div_pos he (by positivity)
  refine ⟨σ,hσ,N,p,v,hr,hn,hp,?_⟩
  intro B D j u a h hh x hx
  apply hacc u a h hh
  intro k _
  simp only [coarseRegisterView]
  generalize H : decodeAddress q k.val = w
  have hlen : w.length ≤ q := H ▸ decodeAddress_length q k.val
  cases w with
  | nil => simpa [coarseValue,wordMoment] using he.le
  | cons i w =>
    simp only [coarseValue,dif_pos hlen]
    apply (hx i w hlen).trans
    calc ((i::w).length:ℝ)*σ ≤ ((q:ℝ)+1)*σ := by
           apply mul_le_mul_of_nonneg_right _ hσ.le
           exact (show ((i::w).length:ℝ) ≤ q by exact_mod_cast hlen).trans (by linarith)
         _ = e := by dsimp [σ]; field_simp

end PredictiveMemory.Cubic
