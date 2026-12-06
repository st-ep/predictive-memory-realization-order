import PredictiveMemory.UpperCycle
import PredictiveMemory.UpperShift

noncomputable section
open Set MeasureTheory Metric Real
open scoped NNReal
namespace PredictiveMemory.Upper
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Uniform control through repeated reuse, valid even in a partial cell.
The ideal record y(a,s) starts from I at clock time a. -/
theorem uniform_slot {H origin o δ width scale σ K : ℝ}
    (hH : 0<H) (h0 : 0≤origin) (ho : 0≤o) (hδ : 0<δ) (hfit : o+δ ≤ 2*H)
    (hw : 0<width) (hstrip : 2*width ≤ δ) (hK : 0≤K) (hσ : 0≤σ)
    (A : ℝ → E →L[ℝ] E) (hA : ∀ s, ‖A s‖ ≤ K) (I : E)
    (χ ρ : ℝ → ℝ) (hg : Continuous χ) (hr : Continuous ρ)
    (hgate : ∀ s, 0≤χ s ∧ χ s≤1)
    (schedule : CellTiming χ ρ H origin o δ width scale)
    (x : ℝ → E) (hinit : x 0 = I)
    (hx : ∀ a b : ℝ, 0≤a → a≤b → OnCell x
      (fun s => χ s • A s (x s) - ρ s • (x s-I)) a b)
    (y : ℝ → ℝ → E) (hy0 : ∀ a, y a a = I)
    (hy : ∀ a b : ℝ, a≤b → OnCell (y a) (fun s => A s (y a s)) a b)
    (damping : exp (-(scale*H/2))*((‖I‖+σ)*exp (K*(2*H))+‖I‖) ≤ σ) :
    ∀ k t, t ∈ Icc (cycleStart H origin k) (cycleStart H origin k+2*H) →
      let a := cycleStart H origin k+o
      dist (x t) (y a (max a (min t (a+δ)))) ≤
        (σ+K*((‖I‖*exp (K*δ))*(2*width))) * exp (K*δ) := by
  let b := cycleStart H origin
  have hb (k : ℕ) : 0 ≤ b k := add_nonneg h0 (mul_nonneg (by positivity) (Nat.cast_nonneg k))
  have hnext (k : ℕ) : b (k+1) = b k+3*H := by simp [b,cycleStart,mul_add,add_assoc]
  have hχ s : |χ s| ≤ 1 := by simpa only [abs_of_nonneg (hgate s).1] using (hgate s).2
  have during (k : ℕ) {l r : ℝ} (hl : b k ≤ l) (hlr : l ≤ r) (hrb : r ≤ b k+2*H) :
      OnCell x (fun s => χ s • A s (x s)) l r :=
    (hx l r ((hb k).trans hl) hlr).congr_field hlr (fun s hs => by
      simp [schedule.no_reset k s (hl.trans hs.1) (hs.2.trans hrb)])
  have first : x (b 0) = I := by
    have eq0 := (hx 0 origin le_rfl h0).constant (t:=origin) (fun s hs => by
      by_cases h : s < origin
      · simp [(schedule.before s h).1,(schedule.before s h).2]
      · have he : s=origin := le_antisymm hs.2 (le_of_not_gt h)
        have hz : b 0 = origin := by simp [b,cycleStart]
        have g := schedule.early 0 s (by change b 0 ≤ s; rw [hz,he])
          (by change s ≤ b 0+o; rw [he,hz]; linarith)
        have r := schedule.no_reset 0 s (by change b 0 ≤ s; rw [hz,he])
          (by change s ≤ b 0+2*H; rw [he,hz]; linarith)
        simp [g,r]) ⟨h0,le_rfl⟩
    simpa [b,cycleStart,hinit] using eq0
  have warm (k : ℕ) : dist (x (b k)) I ≤ σ := by
    induction k with
    | zero => simpa [first] using hσ
    | succ k ih =>
      have hbnd := (during k (l:=b k) (r:=b k+2*H) le_rfl (by linarith) le_rfl).norm_bound
        (by linarith) hK (fun s _ => by
          rw [norm_smul,Real.norm_eq_abs]
          exact (mul_le_mul (hχ s) (((A s).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hA s) (norm_nonneg _))) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
        (t:=b k+2*H) ⟨by linarith,le_rfl⟩
      rw [add_sub_cancel_left] at hbnd
      have hin : ‖x (b k)‖ ≤ ‖I‖+σ := by
        have h := dist_triangle (x (b k)) I 0
        rw [dist_zero_right,dist_zero_right] at h
        linarith
      have hbnd' := hbnd.trans (mul_le_mul_of_nonneg_right hin (exp_pos _).le)
      have hle : b k+2*H ≤ b (k+1) := by rw [hnext]; linarith
      have hreset := (hx _ _ (by linarith [hb k] : 0≤b k+2*H) hle).congr_field hle
        (g:=fun s => (-ρ s) • (x s-I)) (fun s hs => by
          have hh := schedule.late k s (by change b k+o+δ ≤ s; linarith [hs.1]) hs.2
          simp [hh])
      have hrst := idle_reset hle ρ hr hreset
      rw [dist_eq_norm,hrst,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      apply (mul_le_mul (exp_le_exp.mpr (neg_le_neg (schedule.reset_mass k)))
        ((norm_sub_le (x (b k+2*H)) I).trans (add_le_add hbnd' le_rfl)) (norm_nonneg _) (exp_pos _).le).trans damping
  have hE : 1 ≤ exp (K*δ) := Real.one_le_exp (mul_nonneg hK hδ.le)
  have hbudget : σ ≤ (σ+K*((‖I‖*exp (K*δ))*(2*width))) * exp (K*δ) :=
    (le_add_of_nonneg_right (by positivity)).trans (le_mul_of_one_le_right (by positivity) hE)
  intro k t ht
  let a := b k+o
  let e := a+δ
  have hba : b k ≤ a := le_add_of_nonneg_right ho
  have hae : a ≤ e := le_add_of_nonneg_right hδ.le
  have hew : e ≤ b k+2*H := by dsimp [a,e]; linarith
  have early (s : ℝ) (hs : s∈Icc (b k) a) : x s = x (b k) :=
    (during k le_rfl hba (hae.trans hew)).constant
      (fun r hr => by simp [schedule.early k r hr.1 hr.2]) hs
  have after (s : ℝ) (hs : s∈Icc e (b k+2*H)) : x s = x e :=
    (during k (hba.trans hae) hew le_rfl).constant
      (fun r hr => by simp [schedule.late k r hr.1 (hr.2.trans (by rw [hnext]; linarith : b k+2*H ≤ b (k+1)))]) hs
  have entry : dist (x a) (y a a) ≤ σ := by rw [early a ⟨hba,le_rfl⟩,hy0]; exact warm k
  have hi : ∀ s∈Icc a e, ‖y a s‖ ≤ ‖I‖*exp (K*δ) := by
    intro s hs
    have hh := (hy a e hae).norm_bound hae hK (fun l _ => ((A l).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hA l) (norm_nonneg _))) hs
    rw [hy0] at hh
    apply hh.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left _ hK)) (norm_nonneg _))
    linarith [show s≤a+δ from hs.2]
  have strip := cell_strip_budget (a:=a) (b:=e) hw.le (by dsimp [e]; linarith) χ hg hgate
    (fun s hs => schedule.recording k s hs.1 hs.2)
  have active (s : ℝ) (hs : s ∈ Icc a e) :
      dist (x s) (y a s) ≤ (σ+K*((‖I‖*exp (K*δ))*(2*width))) * exp (K*δ) := by
    have h := partial_cell hae hK (mul_nonneg (norm_nonneg _) (exp_pos _).le)
      (fun l _ => hA l) (fun l _ => hχ l) ((continuous_const.sub hg).abs.intervalIntegrable a e)
      hi (during k hba hae hew) (hy a e hae) hs
    apply h.trans
    gcongr
    linarith [show s ≤ a+δ from hs.2]
  change dist (x t) (y a (max a (min t e))) ≤ _
  rcases le_total t a with he|ha
  · rw [min_eq_left (he.trans hae),max_eq_left he,early t ⟨ht.1,he⟩,hy0]
    exact (warm k).trans hbudget
  · rcases le_total t e with h|h
    · rw [min_eq_left h,max_eq_right ha]; exact active t ⟨ha,h⟩
    · rw [min_eq_right h,max_eq_right hae,after t ⟨h,ht.2⟩]; exact active e ⟨hae,le_rfl⟩

end PredictiveMemory.Upper
