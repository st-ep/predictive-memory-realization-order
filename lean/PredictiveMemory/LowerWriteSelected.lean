import PredictiveMemory.LowerWriterSelection
import PredictiveMemory.LowerAccessScale

/-! Finite physical schedule selection at the scales used in the asymptotic
theorem. The orbit from which every test starts lies in the oracle domain. -/
noncomputable section
open Set Metric Matrix MeasureTheory
open scoped NNReal
namespace PredictiveMemory.LowerFamily.PulseLift
open LowerPulse

abbrev writerBudget (n k : ℕ) (κ : ℝ) :=
  testBudget (N n k+n) (κ^2/16) (((N n k+n:ℕ):ℝ)*(2*(n+1:ℝ))^2)

def actualRows {n k : ℕ} (hk : 0<k) (ξ₀ : Units n k) (ell : ℝ≥0) :=
  fun s p => slotAverage ell (writingTrace hk ξ₀ ell s p)

theorem chosen_schedule {n k : ℕ} (hk : 0<k) (ξ₀ : Units n k) {η κ signal : ℝ} {g : ℝ≥0}
    (S : AccessScales n k η κ g signal) (hη : 0<η) (hκ : 0<κ) (oracle : WritingOracle hk ξ₀ η κ g) :
    ∃ s : WritingSchedule, scheduleDuration S.ell s ≤ (writerBudget n k κ : ℝ≥0)*(g+S.ell) ∧
      ∀ a : Joint n k, a ⬝ᵥ a=1 → κ^2/16 ≤ writingEnergy a (frameRows (actualRows hk ξ₀ S.ell) s) := by
  let J := writerBudget n k κ
  let T : ℝ := (J:ℝ)*((g:ℝ)+S.ell)
  have hT := S.total
  change T ≤ 1/100 ∧ T<timeRadius n ∧ size n*T≤η/2 at hT
  have hS : T*size n < 1/4 := by linarith [S.tiny,hT.2.2]
  have hM : 0<N n k+n := Nat.add_pos_left Fintype.card_pos _
  obtain ⟨s,hs,ht,hframe⟩ := fixed_writing_schedule (M:=N n k+n) (level:=κ^2/16)
    (B:=((N n k+n:ℕ):ℝ)*(2*(n+1:ℝ))^2) (by positivity) hM (by positivity)
    S.ell g (actualRows hk ξ₀ S.ell) (by
      intro s hlen htime a ha
      have hs : (s.length+1 : ℝ) ≤ J := by exact_mod_cast (show s.length+1≤J from hlen)
      have hbound := mul_le_mul_of_nonneg_right hs (add_nonneg g.coe_nonneg S.ell.coe_nonneg)
      have htime' : (scheduleDuration S.ell s:ℝ) ≤ (s.length:ℝ)*((g:ℝ)+S.ell) := by exact_mod_cast htime
      have horbit : (scheduleDuration S.ell s:ℝ) + g + S.ell ≤ T := by dsimp [T]; linarith
      have hz (ξ i) := from_zero_bound hk ξ i (baselineEvents S.ell s) (T:=T)
        (by rw [events_time]; linarith [g.coe_nonneg,S.ell.coe_nonneg]) hT.2.1 hS
      obtain ⟨p,hp,hgain⟩ := oracle (baselineState hk S.ell s)
        (fun ξ i => (hz ξ i).1.trans (by linarith [hT.2.2]))
        (fun ξ i => (hz ξ i).2) a ha
      have hp' : (programDuration p:ℝ) ≤ g := hp
      obtain ⟨he,hi,hb,hd⟩ := trace_probe hk ξ₀ S.ell s p (T:=T) (by linarith) hT.2.1 hS
      rw [← he] at hgain
      refine ⟨p,hp,average_row S.ell_pos _ a ha hκ hi hb hd hgain ?_⟩
      simpa only [Nat.cast_add] using S.variation)
  exact ⟨s,ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)),hframe⟩

end PredictiveMemory.LowerFamily.PulseLift
