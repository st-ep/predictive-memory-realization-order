import PredictiveMemory.LowerFamilyProbeData
import PredictiveMemory.LowerSampleChoice
import PredictiveMemory.LowerPulseReadProgram
import PredictiveMemory.LowerMargins

noncomputable section
open Set Finset Matrix Real Filter
open scoped NNReal
namespace PredictiveMemory.LowerFamily.PulseLift
open LowerPulse

private theorem scale_weight (c : ℝ) (L : List Sample) :
    sampleWeight (scaleSamples c L) = |c| *sampleWeight L := by
  induction L with
  | nil => simp [scaleSamples,sampleWeight]
  | cons v L ih =>
    simp only [sampleWeight,scaleSamples,List.map_cons,List.sum_cons,abs_mul,mul_add] at *
    rw [ih]

private theorem read_response_physical {n k : ℕ} (hk : 0<k) (ξ : Units n k) (x : State (n+1)) (p : SignedProgram) :
    readResponse hk ξ (complexify _ x) p = readProbe hk p ξ x := by
  simp [readResponse,readProbe,scaleRead,readEnd,seedRead,readObs,outer]

theorem ProbeFamilies.separate {n k : ℕ} {hk : 0<k} {η κ ζ B : ℝ} {g : ℝ≥0}
    (F : ProbeFamilies (n:=n) hk η B (g:ℝ) (ζ/8)) (hζ : 0<ζ) (hκ : 0≤κ) (hB : 0≤B)
    (hmargin : ζ/sqrt (N n k)*sqrt (N n k)+8*B*κ < 1)
    (hsize : η+(g:ℝ)*size n < 1/4) (htime : (g:ℝ)<timeRadius n) :
    SegmentSeparation n k hk η κ := by
  have hs : 0<sqrt (N n k) := sqrt_pos.mpr (by exact_mod_cast (Fintype.card_pos : 0<N n k))
  apply separation_of_read_samples hk η κ (ζ/sqrt (N n k)) (8*B) (by positivity) hκ hmargin signedInput (readProbe hk)
  intro S
  obtain ⟨L,⟨hcost,hg⟩,hr,_⟩ := F.walsh S
  refine ⟨L,by rw [← sample_weight_fin]; linarith,?_,?_⟩
  · intro i
    have h := hg L[i] (List.getElem_mem ..)
    exact ⟨signed_read_sample hk _ (lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_right h (size_pos n).le) η) (by linarith [hsize]))
      (h.trans_lt htime)⟩
  · intro ξ x hx
    have hcx : ‖complexify _ x‖≤‖x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j =>
      (Complex.norm_real (x j)).le.trans (norm_le_pi_norm x j))
    have h := hr ξ _ (hcx.trans hx)
    simp only [sample_sum_fin,smul_eq_mul,read_response_physical] at h
    exact (le_div_iff₀ hs).2 (by linarith)

theorem ProbeFamilies.writing {n k : ℕ} {hk : 0<k} {η κ ζ B : ℝ} {g : ℝ≥0}
    (F : ProbeFamilies (n:=n) hk η B (g:ℝ) (ζ/8)) (ξ₀ : Units n k)
    (hζ : 0<ζ) (hκ : 0≤κ) (hB : 0≤B)
    (hmargin : ζ/sqrt (N n k)*sqrt ((N n k:ℝ)+n)+8*B*κ < 1/(2*((n:ℝ)+1))) :
    WritingOracle hk ξ₀ η κ g := by
  have hs : 0<sqrt (N n k) := sqrt_pos.mpr (by exact_mod_cast (Fintype.card_pos : 0<N n k))
  apply writing_oracle_of_samples hk ξ₀ (by positivity) hκ hmargin
  intro t
  have translation (j : Fin (n+1)) (ht : ∀ ξ i, localWritingTarget t ξ i = if i=j then 1 else 0) :
      ∃ L : List Sample, sampleWeight L ≤ 8*B ∧ (∀ v∈L, programDuration v.2 ≤ g) ∧
      ∀ ξ i (z : Coord ℂ (extra n)), ‖z‖≤η → (∀ j, (z j).im=0) →
        |localWritingTarget t ξ i - sampleSum (writeSample hk ξ i z) L| ≤ ζ/sqrt (N n k) := by
    obtain ⟨L,⟨hc,hd⟩,hx⟩ := F.translation j
    refine ⟨L,by linarith,fun v hv => hd v hv,?_⟩
    intro ξ i z hz _
    rw [ht]
    apply (le_div_iff₀ hs).2; linarith [hx ξ i z hz]
  cases t with
  | inr j => exact translation j.succ (localWritingTarget_transverse j)
  | inl S =>
    rcases S.eq_empty_or_nonempty with rfl|hS
    · exact translation 0 (fun ξ i => by simp [localWritingTarget_character,character])
    obtain ⟨L,⟨hc,hd⟩,_,hx⟩ := F.walsh S
    let b := 8*(-1:ℝ)^S.card
    have hb : |b|=8 := by simp [b,abs_mul,abs_pow]
    refine ⟨scaleSamples b L,by rw [scale_weight,hb]; linarith,?_,?_⟩
    · intro v hv; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv; exact hd u hu
    · intro ξ i z hz _
      have heq : localWritingTarget (.inl S) ξ i = b*walshTarget S ξ i := by
        rw [localWritingTarget_character]; dsimp [walshTarget,b]
        split_ifs with hi
        swap; simp
        have hp : ((-1:ℝ)^S.card)^2=1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
        linear_combination -(character S ξ)*hp
      rw [heq,sampleSum_scale,smul_eq_mul,← mul_sub,abs_mul,hb]
      apply (le_div_iff₀ hs).2
      linarith [hx ξ i z hz hS]

end PredictiveMemory.LowerFamily.PulseLift
