import PredictiveMemory.BUpperRegisterLayout

/-! Coarse short-cell programs sampled from the admissible measurable inputs.
All samples are fixed lookup data. Signatures are the normalized scalar-input
word records of the same actual programs. -/
noncomputable section
open Set Metric MeasureTheory
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

def rescaledRaw (u : RawInput 1) (a d : ℝ) : RawInput 1 :=
  ⟨fun s => u.val (d*s+a),u.property.comp ((measurable_const.mul measurable_id).add measurable_const)⟩

/-- Time dilation on an actual normalized waveform gives one power of the
physical duration per letter, including on partial cells and at duration zero. -/
theorem wordMoment_rescale (u : RawInput 1) (a d : ℝ) (w : List (Fin 3)) (t : ℝ) :
    wordMoment u (fun _ => 1) a w (d*t+a) = d^w.length * wordMoment (rescaledRaw u a d) (fun _ => 1) 0 w t := by
  induction w generalizing t with
  | nil => simp [wordMoment]
  | cons i w ih =>
    let f (s : ℝ) := signedLetter i (u.val s)*wordMoment u (fun _ => 1) a w s
    have h := intervalIntegral.smul_integral_comp_mul_add (a:=(0:ℝ)) (b:=t) f d a
    rw [mul_zero,zero_add,smul_eq_mul] at h
    change (∫ s in a..(d*t+a), f s) = _
    rw [←h]
    have he (s : ℝ) : f (d*s+a) = d^w.length * (signedLetter i ((rescaledRaw u a d).val s) *
        wordMoment (rescaledRaw u a d) (fun _ => 1) 0 w s) := by
      simp only [f,ih,show (rescaledRaw u a d).val s = u.val (d*s+a) from rfl]; ring
    simp only [he,intervalIntegral.integral_const_mul,wordMoment,List.length_cons,pow_succ]
    ring

def decodeAddress : ℕ → ℕ → List (Fin 3)
  | 0,_ => []
  | q+1,k => if k=0 then [] else ⟨k%4-1,by omega⟩ :: decodeAddress q (k/4)

theorem decodeAddress_length (q k : ℕ) : (decodeAddress q k).length ≤ q := by
  induction q generalizing k with
  | zero => simp [decodeAddress]
  | succ q ih => simp only [decodeAddress]; split_ifs <;> simp [ih]

theorem decode_encode {q : ℕ} (w : List (Fin 3)) (h : w.length ≤ q) : decodeAddress q (wordAddress w) = w := by
  induction q generalizing w with
  | zero => have e : w=[] := List.length_eq_zero_iff.mp (Nat.le_zero.mp h); simp [e,decodeAddress]
  | succ q ih =>
    cases w with
    | nil => simp [decodeAddress,wordAddress]
    | cons i w =>
      have hp : wordAddress (i::w)/4 = wordAddress w := by simp only [wordAddress]; omega
      have hl : wordAddress (i::w)%4-1=i.val := by simp only [wordAddress]; omega
      have hn : wordAddress (i::w) ≠ 0 := by simp [wordAddress]
      rw [decodeAddress,if_neg hn,hp,ih w (by simpa using h)]
      congr 1; exact Fin.ext hl

def cellSignature (q : ℕ) (u : RawInput 1) : State (4^q) := fun k =>
  wordMoment u (fun _ => 1) 0 (decodeAddress q k.val) 1

theorem signature_word {q : ℕ} (u : RawInput 1) (w : List (Fin 3)) (h : w.length ≤ q) :
    cellSignature q u (encodeWord w h) = wordMoment u (fun _ => 1) 0 w 1 := by
  simp [cellSignature,encodeWord,decode_encode w h]

theorem signature_bound (q : ℕ) (u : RawInput 1) : ‖cellSignature q u‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro k
  exact (wordMoment_bound u (moment:=fun _ => 1) (a:=0) (h:=1) zero_le_one (by simp) (decodeAddress q k.val) 1 (by simp)).trans_eq (one_pow _)

/-- A fixed positive mixture of genuine coarse programs. If the normalized
word registers are near an admissible signature, each program given positive
weight matches every low-order coefficient to the stated tolerance. -/
theorem coarse_program_lookup (q : ℕ) {ν : ℝ} (hν : 0 < ν) :
    ∃ (N : ℕ) (program : Fin N → RawInput 1) (w : State (4^q) → State N),
      LocallyLipschitz w ∧ (∀ z i, 0 ≤ w z i) ∧ (∀ z, ∑ i, w z i = 1) ∧
      ∀ (u : RawInput 1) (z : State (4^q)), dist z (cellSignature q u) ≤ ν → ∀ i, 0 < w z i →
        ∀ (v : List (Fin 3)), v.length ≤ q →
        |wordMoment (program i) (fun _ => 1) 0 v 1 - wordMoment u (fun _ => 1) 0 v 1| ≤ 9*ν := by
  letI : Nonempty (RawInput 1) := ⟨⟨fun _ => ⟨0,zero_mem_cube _⟩,measurable_const⟩⟩
  obtain ⟨N,hN,program,hnet⟩ := finite_samples (cellSignature q) 0 (fun u => by simpa using signature_bound q u) hν
  let nodes (j : Fin N) := cellSignature q (program j)
  let root : Fin N := ⟨0,hN⟩
  refine ⟨N,program,lookup nodes root ν,lookup_regular nodes root hν,lookup_nonneg nodes root hν,lookup_sum nodes root hν,?_⟩
  intro u z hz i hi v hv
  obtain ⟨j,hj⟩ := hnet u
  have hj' : dist z (nodes j) ≤ 7*ν := (dist_triangle z (cellSignature q u) (nodes j)).trans (by linarith only [hz,hj,hν])
  have h := lookup_support nodes root hν z ⟨j,hj'⟩ i hi
  have H : dist (nodes i) (cellSignature q u) ≤ 9*ν := (dist_triangle_left _ _ z).trans (by linarith only [h,hz])
  simpa only [nodes,signature_word,Real.dist_eq] using (dist_le_pi_dist (nodes i) (cellSignature q u) (encodeWord v hv)).trans H

end PredictiveMemory.Cubic
