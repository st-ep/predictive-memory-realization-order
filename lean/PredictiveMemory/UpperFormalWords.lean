import PredictiveMemory.UpperFeatures

/-! Universal coefficients of the coordinate differential words, including nilpotence. -/
noncomputable section
open Set Metric Filter
open scoped Topology BigOperators
namespace PredictiveMemory.Upper

def featureWords {n m : ℕ} (p : ℕ) (b : Fin n) : List (Fin (m+1)) → Multiset (Feature n m p)
  | [] => {Sum.inl b}
  | j::w => (featureWords p b w).bind (successors j)

theorem word_grade {n m p : ℕ} (b : Fin n) (w : List (Fin (m+1))) {s : Feature n m p}
    (hs : s∈featureWords p b w) : grade s = 2*w.length := by
  induction w generalizing s with
  | nil =>
    obtain rfl := Multiset.mem_singleton.mp hs
    rfl
  | cons j w ih =>
    obtain ⟨c,hc,hs⟩ := Multiset.mem_bind.mp hs
    rw [successor_grade j hs, ih hc]
    simp; omega

theorem word_nilpotent {n m p : ℕ} (b : Fin n) (w : List (Fin (m+1))) (h : p<w.length) :
    featureWords p b w = 0 := by
  apply Multiset.eq_zero_of_forall_notMem
  intro s hs
  have hg := word_grade b w hs
  have hle := grade_le s
  omega

theorem derivAlong_add {n m : ℕ} (U : NormalizedUnit n m) (j : Fin (m+1))
    {f g : CState n → ℂ} {z : CState n} (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) :
    derivAlong U j (fun w => f w + g w) z = derivAlong U j f z + derivAlong U j g z := by
  have he : fderiv ℂ (fun w => f w+g w) z = fderiv ℂ f z + fderiv ℂ g z :=
    (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  simp [derivAlong,he,mul_add,Finset.sum_add_distrib]

theorem msum_holo {α : Type*} {n : ℕ} (q : Multiset α) {S : Set (CState n)} {f : α → CState n → ℂ}
    (hf : ∀a, DifferentiableOn ℂ (f a) S) : DifferentiableOn ℂ (fun z => msum (fun a => f a z) q) S := by
  induction q using Multiset.induction_on with
  | empty => simp
  | cons a q ih => simpa using (hf a).add ih

theorem derivAlong_msum {α : Type*} {n m : ℕ} (U : NormalizedUnit n m) (j : Fin (m+1))
    (l : Multiset α) {S : Set (CState n)} (hS : IsOpen S) {z : CState n} (hz : z∈S)
    {f : α → CState n → ℂ} (hf : ∀a, DifferentiableOn ℂ (f a) S) :
    derivAlong U j (fun w => msum (fun a => f a w) l) z = msum (fun a => derivAlong U j (f a) z) l := by
  induction l using Multiset.induction_on with
  | empty => simp [derivAlong]
  | cons a l ih =>
    simp only [msum_cons]
    rw [derivAlong_add U j ((hf a).differentiableAt (hS.mem_nhds hz))
      ((msum_holo l hf).differentiableAt (hS.mem_nhds hz)), ih]

/-- All physical word coefficients are obtained by a fixed multiset of monomials;
every term here is independent of the plant before the final evaluation. -/
theorem word_as_features {n m p : ℕ} (U : NormalizedUnit n m) (b : Fin n)
    (w : List (Fin (m+1))) (h : w.length ≤ p) :
    EqOn (wordOp U w (fun z => z b)) (fun z => msum (fun c => evalFeature U c z) (featureWords p b w))
      (complexTube n (1/4)) := by
  induction w with
  | nil => intro z _; simp [wordOp, featureWords, evalFeature]
  | cons j w ih =>
    intro z hz
    have he : wordOp U w (fun z => z b) =ᶠ[𝓝 z] fun y => msum (fun c => evalFeature U c y) (featureWords p b w) :=
      Filter.mem_of_superset ((complexTube_open _ _).mem_nhds hz) (fun _ hy => ih (by simp at h; omega) hy)
    have hder := he.fderiv_eq (𝕜:=ℂ)
    change derivAlong U j _ z = _
    calc
      _ = derivAlong U j (fun y => msum (fun c => evalFeature U c y) (featureWords p b w)) z := by
        unfold derivAlong
        rw [hder]
      _ = _ := by
        rw [derivAlong_msum U j _ (complexTube_open _ _) hz (feature_holo U)]
        simp only [featureWords,msum_bind]
        apply congrArg Multiset.sum
        apply Multiset.map_congr rfl
        intro c hc
        apply feature_action _ _ _ _ hz
        rw [word_grade b w hc]
        simp at h
        omega

end PredictiveMemory.Upper
