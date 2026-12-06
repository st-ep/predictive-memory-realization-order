import PredictiveMemory.LowerFamilyLifts
import PredictiveMemory.LowerWriteSchedule

/-! A common list of actual chronological signed programs for the positive-time
interpolation of an arbitrary finite linear combination of ordered words. -/
noncomputable section
open Set Metric Finset
open scoped NNReal
namespace PredictiveMemory.LowerPulse

def runSigned {n : ℕ} (flow : Bool → (ℂ × (Fin n → ℂ)) → (Fin n → ℂ))
    (x : Fin n → ℂ) (p : SignedProgram) := p.foldl (fun y u => flow u.1 ((u.2:ℝ),y)) x

def sampleProgram : (w : List Bool) → (Fin w.length → ℝ≥0) → SignedProgram
  | [], _ => []
  | a::w,t => sampleProgram w (fun j => t j.castSucc) ++ [(a,t (Fin.last w.length))]

theorem run_sampleProgram {n : ℕ} (flow : Bool → (ℂ × (Fin n → ℂ)) → (Fin n → ℂ))
    (x : Fin n → ℂ) (w : List Bool) (t : Fin w.length → ℝ≥0) :
    runSigned flow x (sampleProgram w t) = wordEnd flow x w (fun i => ((t i:ℝ):ℂ)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [sampleProgram,runSigned,List.foldl_append,List.foldl_cons,List.foldl_nil,wordEnd]
    rw [← ih]; rfl

theorem duration_sampleProgram (w : List Bool) (t : Fin w.length → ℝ≥0) {H : ℝ≥0} (ht : ∀ j, t j ≤ H) :
    programDuration (sampleProgram w t) ≤ w.length*H := by
  induction w with
  | nil => simp [sampleProgram,programDuration]
  | cons a w ih =>
    have h := ih (fun j => t j.castSucc) (fun j => ht j.castSucc)
    simp only [sampleProgram,programDuration,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,List.length_cons,Nat.cast_succ,add_mul,one_mul] at *
    exact add_le_add h (ht _)

abbrev Sample := ℝ × SignedProgram

def sampleRay (w : List Bool) (I : Finset (Fin w.length)) (s : ℝ≥0) : SignedProgram :=
  sampleProgram w (fun i => if i∈I then s else 0)

def wordSamples (p : ℕ) (s : ℝ≥0) (w : List Bool) : List Sample :=
  (Finset.range p).toList.flatMap fun j => (Finset.univ : Finset (Finset (Fin w.length))).toList.map
    fun I => (pulseWeight p w.length s j I, sampleRay w I ((j+1:ℕ)*s))

def sampleSum {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : SignedProgram → E) (ps : List Sample) :=
  (ps.map fun v => v.1 • f v.2).sum

private theorem sum_flat {α E : Type*} [AddMonoid E] (xs : List α) (f : α → List E) :
    (xs.flatMap f).sum = (xs.map (fun x => (f x).sum)).sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [ih]

theorem sampleSum_words {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : SignedProgram → E)
    (p : ℕ) (s : ℝ≥0) (w : List Bool) :
    sampleSum f (wordSamples p s w) = ∑ j ∈ range p, ∑ I : Finset (Fin w.length),
      pulseWeight p w.length s j I • f (sampleRay w I ((j+1:ℕ)*s)) := by
  simp [sampleSum,wordSamples,List.map_flatMap,sum_flat,List.map_map,Function.comp_def,Finset.sum_map_toList]

def sampleWeight (ps : List Sample) : ℝ := (ps.map (fun v => |v.1|)).sum

theorem wordSamples_weight (p : ℕ) (s : ℝ≥0) (hs : 0<s) (w : List Bool) :
    sampleWeight (wordSamples p s w) ≤ 2^p*((2/(s:ℝ))^w.length) := by
  simpa [sampleWeight,wordSamples,List.map_flatMap,sum_flat,List.map_map,Function.comp_def,Finset.sum_map_toList]
    using pulseWeight_budget p w.length (show 0<(s:ℝ) from hs)

theorem wordSamples_duration (p : ℕ) (s : ℝ≥0) (w : List Bool) (b : Sample) (hb : b∈wordSamples p s w) :
    programDuration b.2 ≤ w.length*(p*s) := by
  obtain ⟨j,hj,hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨I,_,rfl⟩ := List.mem_map.mp hb
  apply duration_sampleProgram; intro i
  simp only [Finset.mem_toList,Finset.mem_range] at hj
  split_ifs
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj : ((j+1:ℕ):ℝ≥0)≤p) (zero_le s)
  · exact zero_le _

theorem sampleRay_run {n : ℕ} (flow : Bool → (ℂ × (Fin n → ℂ)) → (Fin n → ℂ))
    (x : Fin n → ℂ) (w : List Bool) (I : Finset (Fin w.length)) (s : ℝ≥0) :
    runSigned flow x (sampleRay w I s) = wordEnd flow x w (ray I ((s:ℝ):ℂ)) := by
  rw [sampleRay,run_sampleProgram]; congr 1; funext i
  change ((↑(if i∈I then s else 0) : ℝ):ℂ) = _ * (if i∈I then 1 else 0)
  split_ifs <;> simp

theorem recover_word {n : ℕ} {Q : Bool → Fin n → MvPolynomial (Fin n) ℝ} {R δ M ρ r B : ℝ}
    (charts : ∀ a, PulseChart (Q a) R δ M) (hM : 0≤M) (hr : 0<r) (hrρ : r<ρ) (hδ : ρ≤δ)
    (x : Fin n → ℂ) (w : List Bool) (ht : ‖x‖+w.length*(ρ*M)<R/2)
    (f : (Fin n → ℂ) → ℂ) (hf : AnalyticOnNhd ℂ f (ball 0 (R/2)))
    (hb : ∀ y∈ball (0:Fin n → ℂ) (R/2), ‖f y‖≤B) (hB : 0≤B)
    (s : ℝ≥0) (hs : 0<s) (p : ℕ) (hp : p*(s:ℝ)<r) :
    ‖lieWord Q w f x - sampleSum (fun t => f (runSigned (fun a => (charts a).flow) x t)) (wordSamples p s w)‖ ≤
      2^p*(((2/r)^w.length*B)*(p*(s:ℝ)/r)^p/(1-p*(s:ℝ)/r)) := by
  rw [sampleSum_words]; simp only [sampleRay_run,NNReal.coe_mul,NNReal.coe_natCast,Complex.ofReal_mul,
    Complex.ofReal_natCast]
  exact lie_word_recovery charts hM hr hrρ hδ x w ht f hf hb hB hs p hp

def scaleSamples (c : ℝ) (xs : List Sample) : List Sample := xs.map fun t => (c*t.1,t.2)

def termSamples (p : ℕ) (s : ℝ≥0) (terms : List LowerFamily.LieExpr.Term) : List Sample :=
  terms.flatMap fun t => scaleSamples t.1 (wordSamples p s t.2.reverse)

theorem sampleSum_scale {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : SignedProgram → E) (c : ℝ)
    (xs : List Sample) : sampleSum f (scaleSamples c xs) = c • sampleSum f xs := by
  induction xs with
  | nil => simp [scaleSamples,sampleSum]
  | cons a xs ih => simp only [sampleSum,scaleSamples,List.map_cons,List.sum_cons,smul_add,mul_smul] at *; rw [ih]

theorem sampleSum_terms {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : SignedProgram → E)
    (p : ℕ) (s : ℝ≥0) (terms : List LowerFamily.LieExpr.Term) :
    sampleSum f (termSamples p s terms) =
    (terms.map fun t => t.1 • sampleSum f (wordSamples p s t.2.reverse)).sum := by
  induction terms with
  | nil => simp [termSamples,sampleSum]
  | cons a as ih =>
    rw [show termSamples p s (a::as)=scaleSamples a.1 (wordSamples p s a.2.reverse) ++ termSamples p s as from rfl]
    rw [show ∀ (xs ys : List Sample), sampleSum f (xs++ys)=sampleSum f xs+sampleSum f ys by simp [sampleSum],sampleSum_scale,ih]; rfl

theorem termSamples_weight (p : ℕ) (s : ℝ≥0) (terms : List LowerFamily.LieExpr.Term) {B : ℝ}
    (hB : ∀ t ∈ terms, sampleWeight (wordSamples p s t.2.reverse)≤B) :
    sampleWeight (termSamples p s terms) ≤ LowerFamily.LieExpr.weight terms * B := by
  have hscale (c : ℝ) (xs : List Sample) : sampleWeight (scaleSamples c xs) = |c| *sampleWeight xs := by
    simp [sampleWeight,scaleSamples,List.map_map,Function.comp_def,abs_mul,List.sum_map_mul_left]
  induction terms with
  | nil => simp [termSamples,sampleWeight,LowerFamily.LieExpr.weight]
  | cons t ts ih =>
    rw [show termSamples p s (t::ts)=scaleSamples t.1 (wordSamples p s t.2.reverse) ++ termSamples p s ts from rfl]
    rw [show ∀ xs ys, sampleWeight (xs++ys)=sampleWeight xs+sampleWeight ys by simp [sampleWeight],hscale]
    simpa [LowerFamily.LieExpr.weight,add_mul] using add_le_add
      (mul_le_mul_of_nonneg_left (hB t (by simp)) (abs_nonneg _)) (ih fun u hu => hB u (by simp [hu]))

theorem termSamples_duration (p : ℕ) (s : ℝ≥0) (terms : List LowerFamily.LieExpr.Term)
    {D : ℕ} (hD : ∀ t∈terms, t.2.length≤D) (b : Sample) (hb : b∈termSamples p s terms) :
    programDuration b.2 ≤ D*(p*s) := by
  obtain ⟨t,ht,hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
  exact (wordSamples_duration _ _ _ q hq).trans (mul_le_mul_of_nonneg_right (by rw [List.length_reverse]; exact_mod_cast hD t ht : (t.2.reverse.length:ℝ≥0)≤D) (zero_le _))

theorem term_error (p : ℕ) (s : ℝ≥0) (f : SignedProgram → ℂ) (v : List Bool → ℂ)
    (terms : List LowerFamily.LieExpr.Term) {E : ℝ}
    (H : ∀ t ∈ terms, ‖v t.2.reverse-sampleSum f (wordSamples p s t.2.reverse)‖≤E) :
    ‖(terms.map (fun a => (a.1:ℂ)*v a.2.reverse)).sum-sampleSum f (termSamples p s terms)‖ ≤
      LowerFamily.LieExpr.weight terms * E := by
  rw [sampleSum_terms]; induction terms with
  | nil => simp [LowerFamily.LieExpr.weight]
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,Complex.real_smul]
    rw [add_sub_add_comm,←mul_sub]
    apply (norm_add_le _ _).trans; rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (add_le_add (mul_le_mul_of_nonneg_left (H t (by simp)) (abs_nonneg _)) (ih fun u hu => H u (by simp [hu]))).trans_eq (by simp [LowerFamily.LieExpr.weight,add_mul])

end PredictiveMemory.LowerPulse
