import PredictiveMemory.UpperBlend
import PredictiveMemory.UpperPartition

noncomputable section
open Set Metric Real
open scoped NNReal
namespace PredictiveMemory.Upper
variable {n m d M : ℕ} {δ η H : ℝ}

private theorem record_regular (H o δ w b : ℝ) : LocallyLipschitz (recordGate H o δ w b) :=
  (gateTrain_regular _ _ _ _).comp (LocallyLipschitz.id.sub (LocallyLipschitz.const b))

private theorem reset_regular (H scale b : ℝ) : LocallyLipschitz (resetGate H scale b) :=
  (show ContDiff ℝ 1 (fun x : ℝ => scale*x) by fun_prop).locallyLipschitz.comp
    ((gateTrain_regular _ _ _ _).comp (LocallyLipschitz.id.sub (LocallyLipschitz.const b)))

/-- Three shifted windows give an autonomous predictor. At every observation
time a positive readout weight selects either a long window or the exact
startup initialization. The gate modulus may depend on the population. -/
theorem BlockScheme.online (S : BlockScheme n m d δ η) (P : Ensemble n m)
    (hH : 0<H) (hδ : 0<δ) (hM : (M:ℝ)*δ=2*H) (hη : 0≤η) {e : ℝ} (he : 0<e) :
    OnlineFeasible P (e+160*sqrt n*(exp (-H/4)+(M:ℝ)*η)) ((3*M)*d+1) := by
  obtain ⟨τ,hτ,hmod⟩ := S.window_modulus P M (R:=‖S.I‖*exp (S.K*δ)) he
  obtain ⟨σ,w,scale,hσ,hw,hstrip,hsc,happrox,hdamp⟩ :=
    slot_parameters hH hδ S.K.2 (norm_nonneg S.I) hτ
  let idx := (finProdFinEquiv : Fin 3 × Fin M ≃ Fin (3*M))
  let gate (t : ℝ) (j : Fin (3*M)) := recordGate H ((idx.symm j).2*δ) δ w ((idx.symm j).1*H) t
  let erase (t : ℝ) (j : Fin (3*M)) := resetGate H scale ((idx.symm j).1*H) t
  have hg (t : ℝ) (j : Fin (3*M)) : 0 ≤ gate t j ∧ gate t j ≤ 1 := gateTrain_bounds .. 
  obtain ⟨Z,x,hinit,hpath,_,hread⟩ := bank_realization S.I S.K (⟨scale,hsc⟩ : ℝ≥0)
    (gate:=gate) (erase:=erase) (locallyLipschitz_fin _ (fun j => record_regular _ _ _ _ _))
    (locallyLipschitz_fin _ (fun j => reset_regular _ _ _)) S.regular
    (fun t j => by rw [abs_of_nonneg (hg t j).1]; exact (hg t j).2)
    (fun t j => by
      change |scale * _| ≤ scale
      have h := gateTrain_bounds (3*H) (5*H/2) (H/2) (H/4) (t-(idx.symm j).1*H)
      rw [abs_of_nonneg (mul_nonneg hsc h.1)]; simpa using mul_le_mul_of_nonneg_left h.2 hsc)
    S.bound (blended S P H) (continuous_blended S P hH)
  refine ⟨Z,?_⟩
  intro u t
  rw [hread]
  apply blended_error S P hH
  intro j hj
  let origin := (j:ℝ)*H
  have horg : 0 ≤ origin := mul_nonneg (Nat.cast_nonneg _) hH.le
  obtain ⟨k, hbt, htb, hs⟩ : ∃ k : ℕ, let b := cycleStart H origin k
      b ≤ (t:ℝ) ∧ (t:ℝ) ≤ b+2*H ∧ (b=0 ∨ H/2 ≤ (t:ℝ)-b) := by
    rcases rawBlend_window j hj with ⟨rfl,ht⟩|⟨k,hl,hu⟩
    · refine ⟨0,?_⟩; simp only [cycleStart,origin,Fin.val_zero,Nat.cast_zero,zero_mul,mul_zero,add_zero]
      exact ⟨t.2,by linarith,Or.inl trivial⟩
    · exact ⟨k,by change (j:ℝ)*H+3*H*k ≤ t; linarith,by dsimp [cycleStart,origin]; linarith, Or.inr hl.le⟩
  have hb : 0 ≤ cycleStart H origin k := add_nonneg horg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
  apply S.active_window P u t hb hbt htb hs hδ hη hM _ hmod
  intro i
  let z := idx (j,i)
  let o := (i:ℝ)*δ
  have ho : 0≤o := mul_nonneg (Nat.cast_nonneg _) hδ.le
  have hfit : o+δ ≤ 2*H := by
    have hi : (i:ℝ)+1 ≤ M := by exact_mod_cast i.isLt
    rw [← hM]; dsimp [o]; nlinarith [mul_le_mul_of_nonneg_right hi hδ.le]
  let A := fun s : ℝ => S.A ((inputRep u).val s)
  let y := fun a s : ℝ => S.ideal (shiftInput u a) (s-a)
  have hx (a b : ℝ) (ha : 0≤a) (hab : a≤b) :
      OnCell (fun s => stateBlock z (x u s)) (fun s =>
        recordGate H o δ w origin s • (A s (stateBlock z (x u s))) -
        resetGate H scale origin s • (stateBlock z (x u s)-S.I)) a b := by
    apply ((onCell_of_path (hpath u ⟨b,ha.trans hab⟩) ha hab le_rfl).block z).congr_field hab
    intro s _
    dsimp only
    rw [block_bankField]
    simp [gate,erase,z,o,origin,A]
  have hslot := uniform_slot hH horg ho hδ hfit hw hstrip S.K.2 hσ.le A
    (fun s => S.bound _) S.I _ _ (record_regular H o δ w origin).continuous
    (reset_regular H scale origin).continuous (fun s => gateTrain_bounds ..)
    (concrete_timing hH ho hδ hfit hw hsc origin) (fun s => stateBlock z (x u s))
    (by dsimp only; rw [hinit,block_bankInit]) hx y (fun a => by simp [y,S.initial])
    (fun a b hab => shifted_onCell (fun x c => S.A c x) u hab (S.solves (shiftInput u a)))
    hdamp k t ⟨hbt,htb⟩
  exact hslot.trans happrox

end PredictiveMemory.Upper
