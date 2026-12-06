import PredictiveMemory.LowerFamilySamples
import PredictiveMemory.LowerFamilyCharts
import PredictiveMemory.LowerExperimentRate

/-! Uniform positive-time reconstruction for every allowed combination of local
pulse words, with total time, interpolation accuracy and coefficient cost. -/
noncomputable section
open Set Metric Finset Real Filter
open scoped Topology NNReal
namespace PredictiveMemory.LowerFamily.PulseLift
open LieExpr LowerPulse

def sampled (p : ℕ) (s : ℝ≥0) (terms : List Term) := termSamples p s terms

def wordSum {m : ℕ} (Q : Bool → Field m) (f : Coord ℂ m → ℂ) (x : Coord ℂ m) (terms : List Term) :=
  (terms.map (fun t => (t.1:ℂ)*lieWord Q t.2.reverse f x)).sum

set_option maxHeartbeats 400000 in
/-- The estimates below remain valid for all families of polynomials, signs,
starting points, and both variational lifts: only the common chart bounds enter. -/
theorem recovery (n Cw D₀ : ℕ) (hD₀ : 0<D₀) {ζ : ℝ} (hζ : 0<ζ) :
    ∃ K₀ : ℝ, 0<K₀ ∧ ∀ K : ℝ, K₀≤K → ∃ C : ℝ, 0<C ∧
    ∀ᶠ k : ℕ in atTop, let d := indexDim n k
      let D := D₀*d*k
      let h := exp (-(K*d))
      ∀ terms : List Term, weight terms≤(k+1:ℝ)^(Cw*d*k) → (∀ t∈terms, t.2.length≤D) →
      ∃ samples : List Sample, sampleWeight samples ≤ exp (C*(d:ℝ)^2*k) ∧
        (∀ b∈samples, (programDuration b.2:ℝ)≤D*h) ∧
        ∀ (Q : Bool → Field (extra n)) (charts : ∀ b, PulseChart (Q b) (1/2) (timeRadius n) (size n))
          (f : Coord ℂ (extra n) → ℂ) (x : Coord ℂ (extra n)), ‖x‖≤1/8 →
          AnalyticOnNhd ℂ f (ball 0 ((1/2:ℝ)/2)) → (∀ y∈ball (0:Coord ℂ (extra n)) ((1/2:ℝ)/2), ‖f y‖≤size n) →
          ‖wordSum Q f x terms - sampleSum (fun b => f (runSigned (fun s => (charts s).flow) x b)) samples‖ *
            sqrt (N n k) ≤ ζ := by
  let r₀ := timeRadius n / 8
  have hr₀ : 0<r₀ := div_pos (timeRadius_pos _) (by norm_num)
  obtain ⟨K₀,hK,H⟩ := experiment_scales n Cw D₀ hD₀ hr₀ (size_pos n).le hζ
  refine ⟨K₀,hK,?_⟩; intro K hK'
  obtain ⟨C,hC,HC⟩ := H K hK'
  refine ⟨C,hC,?_⟩
  filter_upwards [HC,eventually_ge_atTop (1:ℕ)] with k Hk hk
  let d := indexDim n k; let D := D₀*d*k; let p := D+1
  let h := exp (-(K*d)); let s := h/p; let r := r₀/p; let ρ := 2*r; let M := size n
  let W := (k+1:ℝ)^(Cw*d*k); let B := exp (C*(d:ℝ)^2*k); let G := sqrt (N n k)
  have hp : (1:ℝ)≤p := by exact_mod_cast (by dsimp [p]; omega : 1≤p)
  have hp0 : (0:ℝ)<p := zero_lt_one.trans_le hp
  have hr : 0<r := div_pos hr₀ hp0
  have hρ : r<ρ := by dsimp [ρ]; linarith
  have hδ : ρ≤timeRadius n := by
    have h1 := div_le_self hr₀.le hp; change 2*(r₀/p)≤_; dsimp [r₀] at h1 ⊢; linarith [timeRadius_pos n]
  have hG : 0<G := by apply sqrt_pos.2; exact_mod_cast (Fintype.card_pos : 0<N n k)
  have hW : 0<W := by dsimp [W]; positivity
  have hs : 0<s := Hk.1; have hpr : (p:ℝ)*s<r := Hk.2.1
  let sn : ℝ≥0 := ⟨s,hs.le⟩
  dsimp only
  intro terms ht hl
  change weight terms≤W at ht
  have hlen (t : Term) (ht : t∈terms) : t.2.reverse.length≤D := by simpa using hl t ht
  have htime (q : ℕ) (hq : q≤D) : q*(ρ*M)≤1/16 := by
    have hqp : (q:ℝ)≤p := by exact_mod_cast hq.trans (Nat.le_succ _)
    have hn := mul_le_mul_of_nonneg_right hqp (show 0≤ρ*M from mul_nonneg (hr.trans hρ).le (size_pos _).le)
    have he : (p:ℝ)*(ρ*M)=1/64 := by dsimp [ρ,M,r,r₀,timeRadius]; field_simp [hp0.ne',(size_pos n).ne']; ring
    linarith
  refine ⟨sampled p sn terms,?_,?_,?_⟩
  · apply (termSamples_weight p sn terms (B:=B/W) ?_).trans
    · change weight terms*(B/W)≤B
      exact (mul_le_mul_of_nonneg_right ht (by dsimp [B]; positivity)).trans_eq (by field_simp)
    · intro t hm; apply (wordSamples_weight p sn hs t.2.reverse).trans
      apply (le_div_iff₀ hW).mpr; rw [mul_comm]
      exact (Hk.2.2 _ (hlen t hm)).2
  · intro b hb
    have HH := termSamples_duration p sn terms hl b hb
    have hh : (p:ℝ)*s=h := by dsimp [s]; field_simp
    change (programDuration b.2:ℝ) ≤ D*h
    have ha : (programDuration b.2:ℝ) ≤ (((D:ℝ≥0)*(p*sn):ℝ≥0):ℝ) := HH
    simpa only [NNReal.coe_mul,NNReal.coe_natCast,show (sn:ℝ)=s from rfl,hh] using ha
  · intro Q charts f x hx hf hb
    let flow := fun s => (charts s).flow
    let evalP := fun b => f (runSigned flow x b)
    let evalW := fun w => lieWord Q w f x
    have per (t : Term) (hm : t∈terms) :
        ‖evalW t.2.reverse - sampleSum evalP (wordSamples p sn t.2.reverse)‖≤ζ/(W*G) := by
      have hq := hlen t hm
      have hfit : ‖x‖ + ((t.2.reverse.length:ℝ) * (ρ*M)) < (1/2:ℝ)/2 := by
        linarith only [hx,htime _ hq]
      have raised :=  recover_word (Q:=Q) charts (size_pos n).le hr hρ hδ x t.2.reverse hfit f hf hb (size_pos n).le sn hs p hpr
      apply raised.trans
      let error := 2^p*(((2/r)^t.2.reverse.length*M)*(p*s/r)^p/(1-p*s/r))
      change error ≤ ζ/(W*G)
      apply (le_div_iff₀ (mul_pos hW hG)).mpr
      have he : W*error*G≤ζ := (Hk.2.2 _ hq).1
      rwa [← mul_assoc,mul_comm error W]
    have HE := term_error p sn evalP evalW terms per
    apply (mul_le_mul_of_nonneg_right HE hG.le).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity)) hG.le).trans_eq
    field_simp

end PredictiveMemory.LowerFamily.PulseLift
