import PredictiveMemory.BExperimentBankLocal
import PredictiveMemory.BExperimentCycleReset

/-! Decompose the very same drive used by the bank into translated local
passes. Once a pass parks, every state and input component is exactly zero. -/
noncomputable section
open Real Set
open scoped NNReal BigOperators
namespace PredictiveMemory.CubicExperiment.Calendar
open PreparedPath Replay
variable {k S : ℕ}

/-- This is the path of the singleton segment in the actual array bank. -/
def arrayPath (D : ScoreDesign k S) (J : ℕ) (P T lane : ℝ) (v : Fin (J*S) → ℝ) :=
  let e := Fintype.equivFin ↥(markerSet D)
  superpose (writesBase J P T lane (fun i => (e.symm i).val.2) (fun i => D.width (e.symm i).val.1))
    (payload P T lane (D.width k) (fun l => D.daughter l k)) v

theorem design_write (D : ScoreDesign k S) (J : ℕ) (P H : ℝ≥0) (T : ℝ) (p : WriteSphere (J*S/4)) :
    (designBank D J P H T).writes p = [(arrayPath D J P T (4/100) (entries p)).segment H] :=
  arrayBank_write .. 

theorem design_read (D : ScoreDesign k S) (J : ℕ) (P H : ℝ≥0) (T : ℝ) (p : WriteSphere (J*S/4)) :
    (designBank D J P H T).reads p =
      [(arrayPath D J P T (5/100) (fun i => sign (entries p i))).segment (J*P+2*H)] :=
  arrayBank_read ..

theorem arrayPath_val (D : ScoreDesign k S) (J : ℕ) (P T lane : ℝ) (v : Fin (J*S) → ℝ)
    (c : Component) (t : ℝ) :
    val (arrayPath D J P T lane v) c t =
      ∑ i : Fin J, val (localPass D T lane (fun l => v (finProdFinEquiv (i,l)))) c (t-i.val*P) := by
  let e := Fintype.equivFin ↥(markerSet D)
  have ha (i : Fin J) :
      (∑ j, val (markerPulse lane (crossing lane (e.symm j).val.2) (T*D.width (e.symm j).val.1/lane)) c (t-i.val*P)) =
        ∑ m : ↥(markerSet D), val (patchPath D T lane (.inl m)) c (t-i.val*P) :=
    Equiv.sum_comp e.symm (fun m => val (patchPath D T lane (.inl m)) c (t-i.val*P))
  have hb : (∑ z : Fin (J*S), v z*val (payload (J:=J) P T lane (D.width k) (fun l => D.daughter l k) z) c t) =
      ∑ i : Fin J, ∑ l : Fin S, v (finProdFinEquiv (i,l))*val (patchPath D T lane (.inr l)) c (t-i.val*P) := by
    rw [← Fintype.sum_prod_type']
    rw [← Equiv.sum_comp (finProdFinEquiv (m:=J) (n:=S)) (fun z => v z*val (payload (J:=J) P T lane (D.width k) (fun l => D.daughter l k) z) c t)]
    apply Finset.sum_congr rfl
    rintro ⟨i,l⟩ _
    simp [payload,patchPath,leafPath,val_shift]
  rw [arrayPath,val_superpose,writesBase,val_superpose,val_scale,zero_mul,zero_add,hb]
  simp only [localPass_val,Fintype.sum_sum_type,patchValue,one_mul,val_shift,pass,val_superpose,Finset.sum_add_distrib]
  change _ = (∑ i : Fin J, val (nominal lane) c (t-i.val*P))+
    ((∑ i : Fin J, ∑ m : ↥(markerSet D), val (patchPath D T lane (.inl m)) c (t-i.val*P))+
    (∑ i : Fin J, ∑ l : Fin S, v (finProdFinEquiv (i,l))*val (patchPath D T lane (.inr l)) c (t-i.val*P)))
  simp only [← ha, e]
  ring

private theorem nominal_acc_off {t : ℝ} (ht : t ∉ Icc (0:ℝ) 4) (lane : ℝ) : (nominal lane).acceleration t=0 := by
  change 6*lane*((-1)*(burst 0 _).acceleration t+((burst (2/3) _).acceleration t+
    ((-1)*(burst (7/3) _).acceleration t+(burst (10/3) _).acceleration t)))=0
  simp only [burst_acceleration (by norm_num : (0:ℝ) ≤ 1/3),burst_acceleration (by norm_num : (0:ℝ) ≤ 2/3)]
  have h₁ : t ∉ Ioc (0:ℝ) (0+1/3) := fun h => ht ⟨h.1.le,by linarith [h.2]⟩
  have h₂ : t ∉ Ioc (2/3:ℝ) (2/3+2/3) := fun h => ht ⟨by linarith [h.1],by linarith [h.2]⟩
  have h₃ : t ∉ Ioc (7/3:ℝ) (7/3+2/3) := fun h => ht ⟨by linarith [h.1],by linarith [h.2]⟩
  have h₄ : t ∉ Ioc (10/3:ℝ) (10/3+1/3) := fun h => ht ⟨by linarith [h.1],by linarith [h.2]⟩
  rw [if_neg h₁,if_neg h₂,if_neg h₃,if_neg h₄]; ring

theorem chart_central {lane t : ℝ} (hl : 0 < lane) (hx : chart lane t ∈ Icc (-lane) lane) :
    t ∈ Icc (4/3:ℝ) (7/3) := by
  obtain ⟨a,b⟩ := hx
  unfold chart at a b
  constructor <;> by_contra! h <;> nlinarith [mul_lt_mul_of_pos_left h hl]

theorem localPass_off {D : ScoreDesign k S} {T lo root lane : ℝ} (hD : PatchGeometry D T lo root)
    (hT : 1 ≤ T) (hl : 0 < lane) (hsite : Icc lo (lo+root) ⊆ Icc (-lane) lane)
    (v : Fin S → ℝ) {t : ℝ} (ht : t ∉ Icc (0:ℝ) 4) (c : Component) :
    val (localPass D T lane v) c t=0 := by
  have hb (p : Patch D) : chart lane t ∉ band D T p := by
    intro hx
    obtain ⟨a,b⟩ := chart_central hl (hsite (hD.bounds p hx))
    exact ht ⟨by linarith,by linarith⟩
  rw [localPass_plain D hT hl _ c hb]
  apply val_zero
  have hn : (nominal lane).displacement t=0 ∧ (nominal lane).speed t=0 := by
    rcases le_or_gt t 0 with h | h
    · exact nominal_before h lane
    · exact nominal_rest (by by_contra! h'; exact ht ⟨h.le,by linarith⟩) lane
  exact ⟨hn.1,hn.2,nominal_acc_off ht lane⟩

theorem arrayPath_on {D : ScoreDesign k S} {T lo root lane P : ℝ} (hD : PatchGeometry D T lo root)
    (hT : 1 ≤ T) (hl : 0 < lane) (hsite : Icc lo (lo+root) ⊆ Icc (-lane) lane) (hP : 4 < P)
    {J : ℕ} (v : Fin (J*S) → ℝ) (i : Fin J) {t : ℝ} (ht : t-i.val*P ∈ Icc (0:ℝ) 4) (c : Component) :
    val (arrayPath D J P T lane v) c t =
      val (localPass D T lane (fun l => v (finProdFinEquiv (i,l)))) c (t-i.val*P) := by
  rw [arrayPath_val]
  apply Finset.sum_eq_single i _ (by simp)
  intro j _ hji
  apply localPass_off hD hT hl hsite
  intro hj
  have hP₀ : 0 ≤ P := by linarith
  rcases lt_or_gt_of_ne hji with h | h
  · have hn : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right hn hP₀,ht.1,hj.2]
  · have hn : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right hn hP₀,ht.2,hj.1]

theorem arrayPath_quiet {D : ScoreDesign k S} {T lo root lane P : ℝ} (hD : PatchGeometry D T lo root)
    (hT : 1 ≤ T) (hl : 0 < lane) (hsite : Icc lo (lo+root) ⊆ Icc (-lane) lane)
    {J : ℕ} (v : Fin (J*S) → ℝ) {t : ℝ} (ht : ∀ i : Fin J, t-i.val*P ∉ Icc (0:ℝ) 4) (c : Component) :
    val (arrayPath D J P T lane v) c t=0 := by
  rw [arrayPath_val]
  exact Finset.sum_eq_zero (fun i _ => localPass_off hD hT hl hsite _ (ht i) c)

end PredictiveMemory.CubicExperiment.Calendar
