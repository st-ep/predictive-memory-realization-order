import PredictiveMemory.BUpperChronological
import PredictiveMemory.BUpperWordExpansion

/-! Chronological expansion on the three nonnegative recorder letters, with
the derivative at each earliest instant evaluated on the true trajectory. -/
noncomputable section
open Set Metric MeasureTheory Filter Finset
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

def letterField (j : Fin 3) : Fin 2 := if j=0 then 0 else 1
def letterSign (j : Fin 3) : ℝ := if j=2 then -1 else 1

def physicalWord (w : List (Fin 3)) : List (Fin 2) := w.reverse.map letterField

def wordSign (w : List (Fin 3)) : ℝ := (w.map letterSign).prod

theorem physicalWord_snoc (w : List (Fin 3)) (j : Fin 3) :
    physicalWord (w++[j]) = letterField j :: physicalWord w := by simp [physicalWord]

theorem wordSign_snoc (w : List (Fin 3)) (j : Fin 3) :
    wordSign (w++[j]) = wordSign w * letterSign j := by simp [wordSign]

theorem signed_letter_decomposition (v : Control 1) (f : Fin 2 → ℝ) :
    (∑ i, Upper.channel v i * f i) = ∑ j, signedLetter j v*(letterSign j*f (letterField j)) := by
  by_cases h : 0 ≤ v.val 0
  · simp [Fin.sum_univ_succ,Upper.channel,letterField,letterSign,signedLetter,
      max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  · have hv := le_of_not_ge h
    simp [Fin.sum_univ_succ,Upper.channel,letterField,letterSign,signedLetter,
      max_eq_right hv,max_eq_left (neg_nonneg.mpr hv)]

theorem suffix_chart {n : ℕ} (U : NormalizedUnit n 1) (c : Control n) {R B : ℝ}
    (hR : 0 < R) (hR' : R ≤ 1/4) (g : Upper.CState n → ℂ)
    (hg : DifferentiableOn ℂ g (ball (Upper.complexify c.val) R)) (hb : ∀ z ∈ ball (Upper.complexify c.val) R, ‖g z‖ ≤ B)
    (w : List (Fin 2)) :
    ∃ A : ℝ, DifferentiableOn ℂ (Upper.wordOp U w g) (ball (Upper.complexify c.val) (R/2)) ∧
      ∀ z ∈ ball (Upper.complexify c.val) (R/2), ‖Upper.wordOp U w g z‖ ≤ A := by
  let δ := (R/2)/(w.length+1:ℝ)
  have hδ : 0 < δ := div_pos (half_pos hR) (by positivity)
  have hEq : δ*((w.length:ℝ)+1) = R/2 := div_mul_cancel₀ _ (by positivity)
  have hA : R/2+w.length*δ ≤ R := by nlinarith only [hEq,hδ]
  have hsub := ball_subset_ball (x:=Upper.complexify c.val) hA
  exact ⟨_,word_ball_bound U c w (half_pos hR) hδ (hA.trans hR') (hg.mono hsub) (fun _ hz => hb _ (hsub hz))⟩

/-- For every measured time on the cell, return the identity whose final
q-fold coefficient still samples the current state at the earliest instant.
The finite tree is indexed exactly as in the positive-letter recorder. -/
theorem physical_word_expansion {n : ℕ} (U : NormalizedUnit n 1) (c : Control n) {R B : ℝ}
    (hR : 0 < R) (hR' : R ≤ 1/4) (g : Upper.CState n → ℂ)
    (hg : DifferentiableOn ℂ g (ball (Upper.complexify c.val) R)) (hb : ∀ z ∈ ball (Upper.complexify c.val) R, ‖g z‖ ≤ B)
    {u : Input 1} {x : ℝ → State n} {T : ℝ≥0} (hx : SolvesThrough U.field u x T)
    (hc : ∀ s ∈ Icc (0:ℝ) T, x s ∈ cube n)
    (hnear : ∀ s ∈ Icc (0:ℝ) T, Upper.complexify (x s) ∈ ball (Upper.complexify c.val) (R/4))
    (q : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
    let G := fun w s => wordSign w * (Upper.wordOp U (physicalWord w) g
      (Upper.complexify (x (projIcc 0 (T:ℝ) T.coe_nonneg s)))).re
    (g (Upper.complexify (x t))).re =
      (∑ k ∈ range q, branchSum (fun w => G w 0*wordMoment (inputRep u) (fun _ => 1) 0 w t) k []) +
      branchSum (fun w => wordMoment (inputRep u) (G w) 0 w t) q [] := by
  let π := projIcc (0:ℝ) (T:ℝ) T.coe_nonneg
  let X (s : ℝ) := Upper.complexify (x (π s))
  let V (w : List (Fin 2)) (s : ℝ) := (Upper.wordOp U w g (X s)).re
  let G (w : List (Fin 3)) (s : ℝ) := wordSign w * V (physicalWord w) s
  have hr : 0 < R/4 := by positivity
  have hn (s : ℝ) : X s ∈ ball (Upper.complexify c.val) (R/2) :=
    (mem_ball.mp (hnear _ (π s).property)).trans (by linarith)
  have hlip := (Upper.path_lipschitz U hx hc).continuousOn
  have hX : Continuous X := (LowerPulse.complexify n).continuous.comp
    ((continuousOn_iff_continuous_restrict.mp hlip).comp continuous_projIcc)
  have hV (w : List (Fin 2)) : Continuous (V w) :=
    Complex.continuous_re.comp ((suffix_chart U c hR hR' g hg hb w).choose_spec.1.continuousOn.comp_continuous hX hn)
  have hI w s l : IntervalIntegrable (G w) volume s l := (continuous_const.mul (hV _)).intervalIntegrable .. 
  have hEq (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) : X s = Upper.complexify (x s) := by simp [X,π,projIcc_of_mem T.coe_nonneg hs]
  have hrec (w : List (Fin 3)) (_ : w.length < q) (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) :
      G w s = G w 0 + ∑ j : Fin 3, ∫ y in (0:ℝ)..s, signedLetter j ((inputRep u).val y)*G (w++[j]) y := by
    let W := physicalWord w
    have hshort (y : ℝ) (hy : y ∈ Icc (0:ℝ) s) : y ∈ Icc (0:ℝ) T := ⟨hy.1,hy.2.trans hs.2⟩
    obtain ⟨A,hA,hval⟩ := suffix_chart U c hR hR' g hg hb W
    have e := chronological_identity U c (g:=Upper.wordOp U W g) (B:=A) hr (by linarith) 
      (by simpa only [show 2*(R/4)=R/2 by ring] using hA) (by simpa only [show 2*(R/4)=R/2 by ring] using hval)
      (T:=⟨s,hs.1⟩) (fun y hy => hx y (hshort y hy)) (fun y hy => hc y (hshort y hy)) (fun y hy => hnear y (hshort y hy))
    have he : V W s = V W 0 + ∑ j : Fin 2, ∫ y in (0:ℝ)..s, Upper.channel ((inputRep u).val y) j * V (j::W) y := by
      simp only [V,hEq _ hs,hEq _ ⟨le_rfl,T.2⟩]
      apply e.trans
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply intervalIntegral.integral_congr
      intro y hy
      change y ∈ uIcc (0:ℝ) s at hy
      rw [uIcc_of_le hs.1] at hy
      simp only [hEq y (hshort y hy),Upper.wordOp]
    have hI₂ (j : Fin 2) : IntervalIntegrable (fun y => Upper.channel ((inputRep u).val y) j * V (j::W) y) volume 0 s :=
      Upper.channel_mul_integrable u j ((hV _).intervalIntegrable ..)
    have hI₃ (j : Fin 3) : IntervalIntegrable (fun y => signedLetter j ((inputRep u).val y)*G (w++[j]) y) volume 0 s := by
      exact with_letter_integrable (inputRep u) j (hI _ 0 s)
    change wordSign w*V W s = wordSign w*V W 0 + _
    rw [he,mul_add,←intervalIntegral.integral_finset_sum (fun j _ => hI₂ j),
      ←intervalIntegral.integral_finset_sum (fun j _ => hI₃ j),←intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    rw [signed_letter_decomposition _ (fun j => V (j::W) y),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [G,wordSign_snoc,physicalWord_snoc,W]
    ring
  have h := word_expansion (inputRep u) G hI hrec t ht (q:=q)
  simpa only [G,V,wordSign,physicalWord,List.map_nil,List.prod_nil,List.reverse_nil,Upper.wordOp,one_mul,hEq t ht] using h

end PredictiveMemory.Cubic
