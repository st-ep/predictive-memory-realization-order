import PredictiveMemory.BUpperWordTelescope

/-! The forward-sample estimate for every fixed differential order, uniformly
over the normalized unit, its initial states, and the future test. -/
noncomputable section
open Set Filter Metric Real Finset
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

theorem uniform_word_sampler (n q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∃ A : PulseBank,
      (∀ w : List (Fin 2), A.mass w ≤ (C*L^2)^w.length) ∧
      ∀ (U : NormalizedUnit n 1) (x : Control n) (g : Upper.CState n → ℂ),
        DifferentiableOn ℂ g (ball (Upper.complexify x.val) (pulseRange n)) →
        (∀ z ∈ ball (Upper.complexify x.val) (pulseRange n), ‖g z‖ ≤ 20) →
        ∀ (w : List (Fin 2)), w.length ≤ q → ∀ y : Control n, dist y.val x.val ≤ pulseRange n/8 →
          ‖Upper.wordOp U w g (Upper.complexify y.val) - A.word U g w y‖ ≤ exp (-L)/64 ∧
          ∀ h : Upper.CState n → ℂ, (∀ z : Control n, dist z.val x.val < pulseRange n →
            g (Upper.complexify z.val) = h (Upper.complexify z.val)) → A.word U g w y = A.word U h w y := by
  let R := pulseRange n
  let r := R/16
  let c := R/(10000*((q:ℝ)+1))
  let δ := R/(4*((q:ℝ)+1))
  have hR : 0 < R := pulseRange_pos n
  have hRs : R ≤ 1/16 := by
    apply le_trans _ (min_le_right (chordRadius n/4) (1/16))
    apply div_le_self (cellRadius_pos n).le
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hr : 0 < r := div_pos hR (by norm_num)
  have hc : 0 < c := div_pos hR (by positivity)
  have hδ : 0 < δ := div_pos hR (by positivity)
  have hcEq : c*(10000*((q:ℝ)+1)) = R := div_mul_cancel₀ _ (by positivity)
  have hδEq : δ*(4*((q:ℝ)+1)) = R := div_mul_cancel₀ _ (by positivity)
  have hfit : c*480 ≤ r := by dsimp [r]; nlinarith only [hcEq,mul_nonneg hc.le (Nat.cast_nonneg (α:=ℝ) q),hc]
  let A₀ := max 1 (40*(n:ℝ)/δ)
  let B := 20*A₀^q
  have hA₀ : 1 ≤ A₀ := le_max_left _ _
  have hB : 0 < B := by dsimp [B]; positivity [zero_lt_one.trans_le hA₀]
  obtain ⟨C,hC,hbank⟩ := pulse_bank_budget hr (by dsimp [r]; linarith) hc hfit
  let D := 1+4*C
  have hD : 0 < D := by dsimp [D]; positivity
  let E := D^q*(2*B/c)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp hbank
  have htend := (tendsto_pow_mul_exp_neg_atTop_nhds_zero (2*q)).const_mul E
  have hsml : ∀ᶠ L : ℝ in atTop, E*(L^(2*q)*exp (-L)) < 1 := by apply htend.eventually_lt_const; simp
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max 1 L₀),hsml] with L hL hsmall
  have h1 : 1 ≤ L := (le_max_left _ _).trans hL
  obtain ⟨A,hd,hsize,hacc⟩ := hL₀ (2*L) (by linarith [show L₀ ≤ L from (le_max_right _ _).trans hL])
  have hbudget : A.normBound ≤ 4*C*L^2 := hsize.trans_eq (by ring)
  have Hmove (U : NormalizedUnit n 1) (x : Control n) l i : dist (A.next U x l i).val x.val ≤ 20*c :=
    (A.displacement U x l i).trans (by linarith [hd i])
  refine ⟨A,fun w => (A.mass_bound w).trans (pow_le_pow_left₀ A.normBound_nonneg hbudget _),?_⟩
  intro U x g hg hb w hw y hy
  let τ := (2*B/c)*(exp (-(2*L))/64)
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hclose : dist y.val x.val+w.length*(20*c) ≤ R/4 := by
    change dist y.val x.val ≤ R/8 at hy
    have hcount := mul_le_mul_of_nonneg_right (show (w.length:ℝ) ≤ q by exact_mod_cast hw) hc.le
    nlinarith only [hcount,hcEq,hy,hc,hR]
  have hlocal (z : Control n) (hz : dist z.val x.val ≤ R/4) (j : Fin 2) (v : List (Fin 2)) (hv : v.length < q) :
      ‖Upper.derivAlong U j (Upper.wordOp U v g) (Upper.complexify z.val) -
        A.sample U j (fun y => Upper.wordOp U v g (Upper.complexify y.val)) z‖ ≤ τ := by
    have hcount := mul_le_mul_of_nonneg_right (show (v.length:ℝ) ≤ q by exact_mod_cast hv.le) hδ.le
    have hrad : R/2+v.length*δ ≤ R := by nlinarith only [hcount,hδEq,hδ,hR]
    have hsub := ball_subset_ball (x:=Upper.complexify x.val) hrad
    obtain ⟨H,K⟩ := word_ball_bound U x v (half_pos hR) hδ (hrad.trans (by linarith))
      (hg.mono hsub) (fun _ he => hb _ (hsub he))
    have hm : ball (Upper.complexify z.val) (2*r) ⊆ ball (Upper.complexify x.val) (R/2) := by
      intro p hp
      have e := dist_triangle p (Upper.complexify z.val) (Upper.complexify x.val)
      rw [Upper.complexify_dist] at e
      dsimp only [r] at hp
      exact e.trans_lt (by linarith only [hz,mem_ball.mp hp,hR])
    apply hacc U z j _ B hB (H.mono hm)
    intro p hp
    apply (K p (hm hp)).trans
    have hK : (40*(n:ℝ)/δ)^v.length ≤ A₀^q :=
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans (pow_le_pow_right₀ hA₀ hv.le)
    dsimp [B]
    linarith only [hK]
  refine ⟨(A.word_error U x g q (by positivity) hτ (Hmove U) hlocal w hw y hclose).trans ?_,fun h he =>
    A.word_congr U x (Hmove U) (fun z hz => he z (hz.trans_lt (by linarith : R/4 < R))) w y hclose⟩
  have hbig : 1 ≤ 1+A.normBound := le_add_of_nonneg_right A.normBound_nonneg
  have hcost : 1+A.normBound ≤ D*L^2 := by dsimp [D]; nlinarith only [hbudget,one_le_pow₀ h1 (n:=2)]
  have hpow : (1+A.normBound)^w.length ≤ D^q*L^(2*q) := by
    rw [pow_mul,←mul_pow]
    exact (pow_le_pow_right₀ hbig hw).trans (pow_le_pow_left₀ (by linarith) hcost _)
  apply (mul_le_mul_of_nonneg_right hpow hτ).trans
  have hfinal := mul_le_mul_of_nonneg_right hsmall.le (show 0 ≤ exp (-L)/64 by positivity)
  dsimp only [τ,E] at *
  rw [show -(2*L) = -L + -L by ring,exp_add]
  nlinarith only [hfinal]

end PredictiveMemory.Cubic
