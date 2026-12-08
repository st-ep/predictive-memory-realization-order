import PredictiveMemory.BExperimentBankPositive
import PredictiveMemory.BExperimentBankStages

/-! The full positive contribution from all matched core rectangles in the
two true histories. All banks and all polynomial parameters are included. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped BigOperators NNReal Topology
namespace PredictiveMemory.CubicExperiment.Calendar
open Replay ScoreDesign Packing
variable {k S : ℕ}

def blockLength (J : ℕ) (P H : ℝ) := 3*H+J*P
def slotTime (J : ℕ) (P H : ℝ) (b i : ℕ) := (b:ℝ)*blockLength J P H+i*P

def diagonalMass (D : ScoreDesign k S) (J : ℕ) (P H : ℝ) (B : Bank (J*S/4)) (ps : List (WriteSphere (J*S/4)))
    (t : ℝ≥0) (side : Bool) (b : Fin ps.length) (z : Fin (J*S)) :=
  let slot := finProdFinEquiv.symm z
  let w := slotTime J P H b slot.1
  let r := w+H
  ∫ x in D.pairBox slot.2 w r, D.integrand (programInput (B.history side ps)) slot.2 t x

theorem prefix_time (D : ScoreDesign k S) (J : ℕ) (P H : ℝ≥0) (T : ℝ) (side : Bool)
    (ps : List (WriteSphere (J*S/4))) (b : Fin ps.length) :
    (duration (earlier (designBank D J P H T) side ps b):ℝ)=b.val*blockLength J P H := by
  rw [earlier_duration]
  change (((b.val:ℝ≥0)*(H+(J*P+2*H)):ℝ≥0):ℝ)=_
  push_cast; unfold blockLength; ring

theorem diagonal_total_eventually {a c : ℝ} (s : Scales a) (hc : 0 < c)
    (hrad : ∀ m, ∑ j ∈ Finset.range m, SpatialBell.radius c s.β₀ j ≤ 1/4) (accuracy : ℝ) {R : ℕ} (hR : 0 < R) :
    ∀ᶠ N : ℕ in atTop, ∀ (hN : 1 < (N:ℝ)) (hS : 0 < count (2/100) (margin N) (width s N) s.k),
      let S := count (2/100) (margin N) (width s N) s.k
      let D := designAt s (-1/100) (2/100) c accuracy R N hN hS
      ∀ (J : ℕ) (P H : ℝ≥0) (ps : List (WriteSphere (J*S/4))),
        (H:ℝ)=delayCenter N → 4 < (P:ℝ) → J*(P:ℝ) ≤ H → 4 ≤ J*S → ps.length=R →
        let B := designBank D J P H (margin N)
        let t := R*(3*H+J*P)
        (3/200:ℝ)*R*(J*S)*(unitWeight s.k*D.widthMass^2) ≤
          ∑ b, ∑ z, (diagonalMass D J P H B ps t true b z-diagonalMass D J P H B ps t false b z) := by
  filter_upwards [bank_positive_eventually s hc hrad accuracy hR,designAt_lanes s c accuracy R] with N hweight hlau hN hS
  dsimp only
  intro J P H ps he hP hH hM hR'
  let S := count (2/100) (margin N) (width s N) s.k
  let D := designAt s (-1/100) (2/100) c accuracy R N hN hS
  let B := designBank D J P H (margin N)
  let t : ℝ≥0 := R*(3*H+J*P)
  let M := unitWeight s.k*D.widthMass^2
  have hM₀ : 0 ≤ M := mul_nonneg (unitWeight_pos _).le (sq_nonneg _)
  obtain ⟨sw,sr,_⟩ := hlau hN hS
  have ht : (t:ℝ)=(R:ℝ)*blockLength J P H := by simp [t,blockLength]
  have hblock : 0 ≤ blockLength J P H := by unfold blockLength; positivity
  have hHi : (t:ℝ) ≤ 4*R*H := by rw [ht]; unfold blockLength; nlinarith only [mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg R)]
  have per (b : Fin ps.length) : (3/200:ℝ)*(J*S)*M ≤ ∑ z,
      (diagonalMass D J P H B ps t true b z-diagonalMass D J P H B ps t false b z) := by
    let p := chosen ps b
    let weight (side : Bool) (z : Fin (J*S)) :=
      let pair := finProdFinEquiv.symm z
      let w := slotTime J P H b pair.1
      D.coreWeight pair.2 w (w+H) (programInput (B.history side ps)) t
    have idinput (side) : programInput (B.history side ps)=bankInput B (earlier B side ps b) (later B side ps b) (if side then p else -p) p := by
      rw [history_at_stage B side ps b]; rfl
    have idw (side : Bool) (i : Fin J) : writeStart (earlier B side ps b) i P=slotTime J P H b i := by
      rw [writeStart,prefix_time]; rfl
    have idr (side : Bool) (i : Fin J) : readStart (earlier B side ps b) i P H=slotTime J P H b i+H := by
      rw [readStart,prefix_time]; unfold slotTime; ring
    have hrest (side : Bool) : resting (earlier B side ps b) := earlier_rest sw sr hP hH side ps b
    have hw (side : Bool) (z : Fin (J*S)) : M ≤ weight side z := by
      let pair : Fin J × Fin S := finProdFinEquiv.symm z
      let i := pair.1
      let l := pair.2
      change M ≤ D.coreWeight l (slotTime J P H b i) (slotTime J P H b i+H) _ t
      rw [idinput]
      have hnb : (b.val:ℝ)+1 ≤ R := by exact_mod_cast (show b.val+1 ≤ R by omega)
      have hni : (i.val:ℝ)+1 ≤ J := by exact_mod_cast i.isLt
      have hcut : (duration (earlier B side ps b):ℝ)+H+i.val*P+4 ≤ t := by
        rw [prefix_time,ht]
        have hb := mul_le_mul_of_nonneg_right hnb hblock
        have hi := mul_le_mul_of_nonneg_right hni P.2
        have hfin : (i.val:ℝ)*P+4 ≤ (J:ℝ)*P := by
          rw [add_mul,one_mul] at hi
          exact (add_le_add (le_refl ((i.val:ℝ)*P)) hP.le).trans hi
        have hfin' : (H:ℝ)+((i.val:ℝ)*P+4) ≤ blockLength J P H :=
          add_le_add (le_mul_of_one_le_left (show 0 ≤ (H:ℝ) from H.2) (by norm_num : (1:ℝ) ≤ 3)) hfin
        calc _ ≤ b.val*blockLength J P H+blockLength J P H := by
                rw [show (b.val:ℝ)*blockLength J P H+H+(i.val:ℝ)*P+4=(b.val:ℝ)*blockLength J P H+(H+((i.val:ℝ)*P+4)) by ring]
                exact add_le_add le_rfl hfin'
             _ = ((b.val:ℝ)+1)*blockLength J P H := by ring
             _ ≤ _ := hb
      have W := hweight hN hS J P H t (earlier B side ps b) (later B side ps b) (if side then p else -p) p i l he hP hH (hrest side) hcut hHi
      rw [idw,idr] at W
      simpa only [idw,idr] using W
    have factor (side : Bool) (z : Fin (J*S)) :
        diagonalMass D J P H B ps t side b z =
          weight side z*entries (if side then p else -p) z*sign (entries p z)/100 := by
      let pair : Fin J × Fin S := finProdFinEquiv.symm z
      let i := pair.1
      let l := pair.2
      have eq : finProdFinEquiv (i,l)=z := finProdFinEquiv.apply_symm_apply z
      have F := bank_diagonal_factor sw sr hP hH (earlier B side ps b) (later B side ps b)
        (hrest side) (if side then p else -p) p t i l
      dsimp only at F
      rw [idw,idr,eq] at F
      simp only [diagonalMass,weight,idinput]; exact F
    have gain := matched_array_gain (M:=J*S) hM p hM₀ (weight true) (weight false) (hw true) (hw false)
    calc _ = ((3/2:ℝ)*(J*S:ℕ)*M)/100 := by push_cast; ring
         _ ≤ _ := (div_le_div_of_nonneg_right gain (by norm_num : (0:ℝ) ≤ 100)).trans_eq (by
            rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro z _
            rw [factor,factor]; simp [entries_neg]; ring)
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun b _ => per b)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,hR',nsmul_eq_mul] at sum
  apply le_trans _ sum
  exact le_of_eq (by ring)

end PredictiveMemory.CubicExperiment.Calendar
