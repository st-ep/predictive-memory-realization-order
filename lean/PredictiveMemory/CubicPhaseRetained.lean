import PredictiveMemory.CubicPhaseEnvelope
import PredictiveMemory.CubicPhaseTelescope

noncomputable section
open Real Filter Set Finset
namespace PredictiveMemory.CubicExperiment.PhaseGate
open ScoreDesign
variable {a A c : ℝ} {s : Scales a} {N S : ℕ}

def deviation {k : ℕ} (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lane : ℝ) (x : ArmTimes k) :=
  univ.sup' univ_nonempty (fun i : Fin (2*k+1) => max (posError u (x i) (D.center l 0 i)) (velError u (x i) lane))

theorem deviation_spec {k : ℕ} (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lane : ℝ) (x : ArmTimes k) :
    (∀ i, posError u (x i) (D.center l 0 i) ≤ deviation D u l lane x ∧
        velError u (x i) lane ≤ deviation D u l lane x) ∧
    ∃ i, deviation D u l lane x=posError u (x i) (D.center l 0 i) ∨ deviation D u l lane x=velError u (x i) lane := by
  let p := fun i : Fin (2*k+1) => max (posError u (x i) (D.center l 0 i)) (velError u (x i) lane)
  refine ⟨fun i => ⟨(le_max_left ..).trans (le_sup' p (mem_univ i)),(le_max_right ..).trans (le_sup' p (mem_univ i))⟩,?_⟩
  obtain ⟨i,_,e⟩ := exists_mem_eq_sup' univ_nonempty p
  exact ⟨i, (max_cases ..).elim (fun h => Or.inl (e.trans h.1)) (fun h => Or.inr (e.trans h.1))⟩

theorem deviation_bound {k : ℕ} (D : ScoreDesign k S) (u : Input 1) (l : Fin S) {lane : ℝ} (x : ArmTimes k)
    (hx : x ∈ armEvents k) (centers : ∀ i : Fin (2*k+1), |D.center l 0 i| ≤ 2) (hl : |lane| ≤ 1) :
    deviation D u l lane x ∈ Icc (0:ℝ) 4 := by
  have sd := deviation_spec D u l lane x
  refine ⟨(abs_nonneg _).trans (sd.1 0).2,?_⟩
  obtain ⟨i,he⟩ := sd.2
  obtain ⟨ha,hb⟩ := address_bounds u (hx.1.trans (hx.2 i).1)
  rw [abs_le] at ha hb hl
  rcases he with e|e <;> rw [e]
  · have cs := abs_le.mp (centers i)
    rw [posError,position,abs_le]
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,cs.1,cs.2]
  · rw [velError,velocity,abs_le]
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hl.1,hl.2]

def velocityBells {k : ℕ} (D : ScoreDesign k S) (u : Input 1) (lane : ℝ) (x : ArmTimes k) :=
  ∏ i,D.bell ((velocity u (x i)-lane)/D.velocityWidth)

def retained {k : ℕ} (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lane : ℝ) (x : ArmTimes k) :=
  velocityBells D u lane x * ∏ i,D.bell ((position u (x i)-D.center l 0 i)/D.width 0)

def spatial (D : ScoreDesign s.k S) (u : Input 1) (l : Fin S) (lane : ℝ) (x : ArmTimes s.k) :=
  velocityBells D u lane x * ∏ p, ideal D u l x p

def polynomial (F : Table s c A N) (D : ScoreDesign s.k S) (u : Input 1) (l : Fin S) (lane : ℝ) (x : ArmTimes s.k) :=
  velocityBells D u lane x * ∏ p, replacement F D u l x p

theorem polynomial_eq (F : Table s c A N) (D : ScoreDesign s.k S) (u : Input 1) (l : Fin S) (lane : ℝ) (x : ArmTimes s.k) :
    polynomial F D u l lane x = retained D u l lane x *
      ∏ i : Fin s.k × Fin (2*s.k+1), if 2*(i.1.val+1) ≤ i.2.val then
        (F.formula i.1).eval (shift D l i.1 i.2) (atGate u x i.1 i.2) else 1 := by
  simp [polynomial,retained,Fintype.prod_prod_type,Fin.prod_univ_succ (n:=s.k),replacement,ideal,offset,anchor,mul_assoc]

private theorem product_single {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (i : ι)
    (h : ∀ j, f j ∈ Icc (0:ℝ) 1) : ∏ j, f j ≤ f i := by
  rw [← prod_erase_mul _ _ (mem_univ i)]
  exact mul_le_of_le_one_left (h i).1 (prod_le_one (fun j _ => (h j).1) (fun j _ => (h j).2))

theorem retained_bound (D : ScoreDesign s.k S) (u : Input 1) (l : Fin S) (lane : ℝ) (x : ArmTimes s.k)
    (hr : ∀ z, D.bell z ∈ Icc (0:ℝ) 1) (nn : 0 < (N:ℝ)) (tm : 1 ≤ Packing.margin N)
    (wd : D.width 0=(N:ℝ)⁻¹) (wv : D.velocityWidth=Packing.margin N*(N:ℝ)⁻¹)
    (hdev : deviation D u l lane x ≤ 4)
    (tail : ∀ b z : ℝ, 0 ≤ b → b ≤ 4 → (N:ℝ)*b/Packing.margin N ≤ |z| →
        D.bell z ≤ exp (log 4-tailCost c s.β₀*((N:ℝ)*b/Packing.margin N)^s.β₀)) :
    |retained D u l lane x| ≤ exp (log 4-tailCost c s.β₀*((N:ℝ)*deviation D u l lane x/Packing.margin N)^s.β₀) := by
  let b := deviation D u l lane x
  have d := deviation_spec D u l lane x
  let V := fun i => D.bell ((velocity u (x i)-lane)/D.velocityWidth)
  let R := fun i : Fin (2*s.k+1) => D.bell ((position u (x i)-D.center l 0 i)/D.width 0)
  have vr (i) : V i ∈ Icc (0:ℝ) 1 := hr _
  have rr (i) : R i ∈ Icc (0:ℝ) 1 := hr _
  have r0 := prod_nonneg (s:=univ) fun i _ => (rr i).1
  have v0 := prod_nonneg (s:=univ) fun i _ => (vr i).1
  have rp := prod_le_one (s:=univ) (fun i _ => (rr i).1) (fun i _ => (rr i).2)
  have vp := prod_le_one (s:=univ) (fun i _ => (vr i).1) (fun i _ => (vr i).2)
  have bp := (abs_nonneg _).trans (d.1 0).2
  change |(∏ i,V i)*(∏ i,R i)| ≤ _
  rw [abs_of_nonneg (mul_nonneg v0 r0)]
  obtain ⟨i,he|he⟩ := d.2
  · apply ((mul_le_of_le_one_left r0 vp).trans (product_single R i rr)).trans (tail _ _ bp hdev ?_)
    rw [he,wd,div_inv_eq_mul,abs_mul,abs_of_pos nn]
    simpa [posError,mul_comm] using div_le_self (mul_nonneg nn.le (abs_nonneg (position u (x i)-D.center l 0 i))) tm
  · apply ((mul_le_of_le_one_right v0 rp).trans (product_single V i vr)).trans (tail _ _ bp hdev ?_)
    rw [he,wv,abs_div,abs_of_pos (mul_pos (zero_lt_one.trans_le tm) (inv_pos.mpr nn))]
    dsimp [velError]
    field_simp [(zero_lt_one.trans_le tm).ne',nn.ne']
    exact le_rfl

theorem spatial_le_retained (D : ScoreDesign s.k S) (u : Input 1) (l : Fin S) (lane : ℝ) (x : ArmTimes s.k)
    (hr : ∀ z, D.bell z ∈ Icc (0:ℝ) 1) : |spatial D u l lane x| ≤ |retained D u l lane x| := by
  have h (p : Site s.k) : |ideal D u l x p| ≤ 1 := by
    rw [ideal]; split
    · rw [abs_of_nonneg (hr _).1]; exact (hr _).2
    · norm_num
  rw [spatial,retained,abs_mul,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [Fintype.prod_prod_type,Fin.prod_univ_succ,abs_mul]
  have rest : |∏ j : Fin s.k, ∏ q, ideal D u l x (j.succ,q)| ≤ 1 := by
    simp only [abs_prod]
    exact prod_le_one (fun j _ => prod_nonneg (fun _ _ => abs_nonneg _))
      (fun j _ => prod_le_one (fun _ _ => abs_nonneg _) (fun q _ => h (j.succ,q)))
  apply (mul_le_of_le_one_right (abs_nonneg _) rest).trans_eq
  simp [ideal,offset,anchor]

end PredictiveMemory.CubicExperiment.PhaseGate
