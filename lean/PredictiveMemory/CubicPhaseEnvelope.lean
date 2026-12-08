import PredictiveMemory.CubicPhaseTree
import PredictiveMemory.CubicPhaseParents
import PredictiveMemory.CubicBellScales
import PredictiveMemory.BPhysicalDisplacements

noncomputable section
open Filter Set Real Finset
namespace PredictiveMemory.CubicExperiment.PhaseGate
open ScoreDesign

def tailCost (c β : ℝ) := log 4*(c/2)^β

theorem tailCost_pos {c : ℝ} (hc : 0 < c) (β : ℝ) : 0 < tailCost c β := by
  unfold tailCost; positivity [log_pos (by norm_num : (1:ℝ)<4)]

/-- A retained root or velocity bell pays for the maximum unscaled
deviation on one arm. The finite Fourier truncation is valid on its
entire reachable range. -/
theorem retained_tail {c β : ℝ} (hc : 0 < c) (hb : 0 < β) (hb' : β ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ b x : ℝ, 0 ≤ b → b ≤ 4 → (N:ℝ)*b/Packing.margin N ≤ |x| →
    SpatialBell.value c β (N^3) x ≤ exp (log 4 - tailCost c β*((N:ℝ)*b/Packing.margin N)^β) := by
  have hL := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  filter_upwards [hL,eventually_ge_atTop ⌈2*c+2⌉₊,eventually_ge_atTop 2] with N lg hn nn b x hbp hb4 hx
  have n1 : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have nc := (Nat.le_ceil (2*c+2)).trans (Nat.cast_le.mpr hn)
  let y := (N:ℝ)*b/Packing.margin N
  have t1 : 1 ≤ Packing.margin N := one_le_pow₀ lg
  have yp : 0 ≤ y := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hbp) (zero_le_one.trans t1)
  have yl : y ≤ N*4 := (div_le_self (mul_nonneg (Nat.cast_nonneg _) hbp) t1).trans
    (mul_le_mul_of_nonneg_left hb4 (Nat.cast_nonneg _))
  have z := SpatialBell.tail_uniform hc hb (N^3) yp hx
  have bp : 0 ≤ c*y/2 := by positivity
  have n3 : (1:ℝ) ≤ ((N^3:ℕ):ℝ) := by push_cast; exact one_le_pow₀ n1
  have pow_le : (c*y/2)^β ≤ ((N^3:ℕ):ℝ) := by
    by_cases u : 1 ≤ c*y/2
    · calc (c*y/2)^β ≤ c*y/2 := by simpa using rpow_le_rpow_of_exponent_le u hb'
           _ ≤ (N:ℝ)^2 := by nlinarith only [mul_le_mul_of_nonneg_left yl hc.le,
              mul_le_mul_of_nonneg_left (show 2*c ≤ N by linarith only [nc]) (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
           _ ≤ _ := by push_cast; exact pow_le_pow_right₀ n1 (by decide : 2 ≤ 3)
    · exact (rpow_le_one bp (le_of_not_ge u) hb.le).trans n3
  rw [min_eq_right pow_le] at z
  apply z.trans_eq
  rw [show c*y/2=(c/2)*y by ring,mul_rpow (by positivity) yp]
  dsimp only [tailCost,y]
  ring_nf

/-- One bound covers the negative parts of all five displacements of a
higher-level gate. The retained centers are in increasing root order. -/
theorem arguments_negative {k S : ℕ} (D : ScoreDesign k S) (u : Input 1) (x : ArmTimes k)
    (hx : x ∈ armEvents k) (l : Fin S) {T lane b : ℝ} (g : TreeGeometry D l T) (hT : 0 ≤ T)
    (pr : ∀ i, posError u (x i) (D.center l 0 i) ≤ b) (vr : ∀ i, velError u (x i) lane ≤ b)
    (j : Fin k) (q : Fin (2*k+1)) :
    ∀ i, -(3*b) ≤ atGate u x j q i ∧ atGate u x j q i ≤ 8 := by
  let t := idx (k:=k) (2*k) le_rfl
  have ht : atLabel x (2*k)=x t := at_idx ..
  have hb : 0 ≤ b := (abs_nonneg _).trans (vr q)
  have hk := D.depth_pos
  have hit : D.center l 0 t = D.daughter l 0 := by
    simp [ScoreDesign.center,hk.ne',t,idx,show 2*k ≠ 0 by omega,show 2*k ≠ 1 by omega]
  have cmax (i : Fin (2*k+1)) : D.center l 0 i ≤ D.center l 0 t := by
    rw [hit,(g.separated 0 hk).2]
    exact (center_interval g hT hk i.val).2
  have bd (h : Bool) (i : Fin (2*k+1)) : -(3*b) ≤ disp u h (x t) (x i) ∧ disp u h (x t) (x i) ≤ 8 := by
    have e := (le_max_right 0 _).trans (disp_negative u h (cmax i) (x t) (x i) lane)
    unfold tilt at e
    refine ⟨by linarith only [e,pr t,pr i,vr t,vr i,hb],?_⟩
    exact (le_abs_self _).trans ((disp_bound u h (hx.1.trans (hx.2 t).1) (hx.1.trans (hx.2 i).1)).trans (by norm_num))
  rw [atGate,ht,at_idx x (2*j.val) (by omega),at_idx x (2*j.val+1) (by omega)]
  intro i; fin_cases i <;> exact bd _ _

def armPower (k : ℕ) := 5*(k*(2*k+1))

/-- A single maximum over label deviations suffices for the product of
all higher gates. The prefactor depends only on the depth. -/
theorem higher_growth {a A c : ℝ} {s : Scales a} {N S : ℕ} (F : Table s c A N)
    (D : ScoreDesign s.k S) (u : Input 1) (x : ArmTimes s.k) (hx : x ∈ armEvents s.k)
    (l : Fin S) {T lane b : ℝ} (g : TreeGeometry D l T) (hT : 0 ≤ T)
    (pr : ∀ i, posError u (x i) (D.center l 0 i) ≤ b) (vr : ∀ i, velError u (x i) lane ≤ b) :
    |∏ i : Fin s.k × Fin (2*s.k+1), if 2*(i.1.val+1) ≤ i.2.val then
      (F.formula i.1).eval (shift D l i.1 i.2) (atGate u x i.1 i.2) else 1| ≤
        2^armPower s.k*exp (8*(armPower s.k:ℝ)*(N:ℝ)^s.dStar*sqrt b) := by
  have bp : 0 ≤ b := (abs_nonneg _).trans (vr 0)
  have p := rpow_nonneg (Nat.cast_nonneg N) s.dStar
  have e : 1 ≤ exp (4*(N:ℝ)^s.dStar*sqrt (3*b)) := one_le_exp (by positivity)
  let B := 2*exp (4*(N:ℝ)^s.dStar*sqrt (3*b))
  have B1 : 1 ≤ B := by dsimp [B]; linarith only [e]
  rw [abs_prod]
  apply (prod_le_prod (g:=fun _ => B^5) (fun _ _ => abs_nonneg _) (fun i _ => ?_)).trans
    (b := ∏ _ : Fin s.k × Fin (2*s.k+1), B^5) ?_
  · simp only [prod_const,card_univ,Fintype.card_prod,Fintype.card_fin,← pow_mul]
    change B^(armPower s.k) ≤ _
    rw [show B=2*exp (4*(N:ℝ)^s.dStar*sqrt (3*b)) by rfl,mul_pow,← exp_nat_mul]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    have sh : sqrt (3*b) ≤ 2*sqrt b := by
      rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
      gcongr; exact (sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
    have mul := mul_le_mul_of_nonneg_left sh (mul_nonneg (Nat.cast_nonneg (armPower s.k)) p)
    nlinarith only [mul]
  · split
    · exact F.growth i.1 _ _ (by positivity : 0 ≤ 3*b) (arguments_negative D u x hx l g hT pr vr i.1 i.2)
    · simpa using (one_le_pow₀ B1 (n:=5))

end PredictiveMemory.CubicExperiment.PhaseGate
