import PredictiveMemory.BExperimentBankMatched
import PredictiveMemory.BExperimentBankDesign

/-! A matched write and common read within a true bank, with arbitrary earlier
and later input. The signed factor and positive kernel weight refer to the
same input and the same test rectangle. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped BigOperators NNReal
namespace PredictiveMemory.CubicExperiment.Calendar
open PreparedPath Replay ScoreDesign
variable {k S : ℕ}

def bankInput {d : ℕ} (B : Bank d) (ss vv : List Segment) (p q : WriteSphere d) : Input 1 :=
  programInput (((ss++B.writes p)++B.reads q)++vv)

def writeStart {J : ℕ} (ss : List Segment) (i : Fin J) (P : ℝ) := (duration ss:ℝ)+i.val*P

def readStart {J : ℕ} (ss : List Segment) (i : Fin J) (P H : ℝ) := ((duration ss:ℝ)+H)+i.val*P

theorem start_write {D : ScoreDesign k S} {J : ℕ} {P H : ℝ≥0} {T : ℝ}
    (ss : List Segment) (p : WriteSphere (J*S/4)) : (duration (ss++(designBank D J P H T).writes p):ℝ)=(duration ss:ℝ)+H := by
  rw [duration_append,Bank.duration_write]; rfl

theorem input_write (D : ScoreDesign k S) {J : ℕ} {P H : ℝ≥0} (T : ℝ) (ss vv : List Segment) (p q : WriteSphere (J*S/4)) :
    bankInput (designBank D J P H T) ss vv p q =
      programInput ((ss++[(arrayPath D J P T (4/100) (entries p)).segment H])++((designBank D J P H T).reads q++vv)) := by
  rw [bankInput,design_write,List.append_assoc (ss++_)]

theorem input_read (D : ScoreDesign k S) {J : ℕ} {P H : ℝ≥0} (T : ℝ) (ss vv : List Segment) (p q : WriteSphere (J*S/4)) :
    bankInput (designBank D J P H T) ss vv p q =
      programInput (((ss++(designBank D J P H T).writes p)++
        [(arrayPath D J P T (5/100) (fun z => sign (entries q z))).segment (J*P+2*H)])++vv) := by
  rw [bankInput,design_read]

theorem bank_diagonal_factor {D : ScoreDesign k S} {T lo root : ℝ} (sw : LaneSettings D T lo root (4/100))
    (sr : LaneSettings D T lo root (5/100)) {J : ℕ} {P H : ℝ≥0} (hP : 4 < (P:ℝ)) (hH : J*(P:ℝ) ≤ H)
    (ss vv : List Segment) (hs : resting ss) (p q : WriteSphere (J*S/4)) (t : ℝ≥0) (i : Fin J) (l : Fin S) :
    let u := bankInput (designBank D J P H T) ss vv p q
    let w := writeStart ss i P
    let r := readStart ss i P H
    let e := finProdFinEquiv (i,l)
    (∫ x in D.pairBox l w r, D.integrand u l t x) =
      D.coreWeight l w r u t*entries p e*sign (entries q e)/100 := by
  let B := designBank D J P H T
  apply core_factor
  · rw [input_write D T ss vv p q]
    exact sw.observed_terminal hP _ (abs_entry_le p) H hH ss (B.reads q++vv) hs i l
  · rw [input_read D T ss vv p q]
    have H₁ : J*(P:ℝ) ≤ ((J*P+2*H:ℝ≥0):ℝ) := by push_cast; exact le_add_of_nonneg_right (by positivity)
    have hh := sr.observed_terminal hP (fun z => sign (entries q z)) (fun _ => sign_bound _) _ H₁
      (ss++B.writes p) vv (after_write sw hP hH ss hs p) i l
    simpa only [start_write,B,readStart] using hh

/-- Every lower bound for the two arm endpoint kernels now yields a lower
bound on the actual observed rectangular contribution, with separate pasts. -/
theorem bank_diagonal_weight {D : ScoreDesign k S} {T lo root : ℝ} (sw : LaneSettings D T lo root (4/100))
    (sr : LaneSettings D T lo root (5/100)) {J : ℕ} {P H : ℝ≥0} (hP : 4 < (P:ℝ)) (hH : J*(P:ℝ) ≤ H)
    (ss vv : List Segment) (hs : resting ss) (p q : WriteSphere (J*S/4)) (t : ℝ≥0) (i : Fin J) (l : Fin S)
    (geom : TreeGeometry D l T) {b c E K Z : ℝ} (hb : b ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1)
    (hbell : ∀ y, |y| ≤ 1 → b ≤ D.bell y) (hvel : c ≤ 2*((4/100:ℝ)-D.velocityWidth))
    (he : 0 ≤ E) (hk : 0 ≤ K) (hz : 0 ≤ Z)
    (hspan : ∀ y ∈ Icc (0:ℝ) (11*T*D.width 0/(4/100)), E ≤ |D.span y|)
    (hdelay : ∀ y ∈ Icc ((H:ℝ)-4) (H+4), K ≤ D.delay y)
    (hsmooth : ∀ y ∈ Icc ((t:ℝ)-((duration ss:ℝ)+H+i.val*P+4)) ((t:ℝ)-((duration ss:ℝ)+H+i.val*P)), Z ≤ D.smoothing y) :
    let u := bankInput (designBank D J P H T) ss vv p q
    let w := writeStart ss i P
    let r := readStart ss i P H
    let A := E*(b^(k+2)*c)^(2*k+1)
    (A*K*A*Z)*(D.widthMass/(32*(4/100:ℝ))^(2*k+1))*(D.widthMass/(32*(5/100:ℝ))^(2*k+1)) ≤ D.coreWeight l w r u t := by
  let B := designBank D J P H T
  let w := writeStart ss i P
  let r := readStart ss i P H
  let A := E*(b^(k+2)*c)^(2*k+1)
  have hA : 0 ≤ A := mul_nonneg he (pow_nonneg (mul_nonneg (pow_nonneg hb.1 _) hc.1) _)
  have times {lane : ℝ} (s : LaneSettings D T lo root lane) (start : ℝ) {x : ArmTimes k} (hx : x ∈ D.clockBox l start lane)
      (q : Fin (2*k+1)) : x q-start ∈ Icc (0:ℝ) 4 :=
    (s.core_sample l (fun _ => 0) (by simp) (D.clock_core_position l start s.lane_pos (i:=q) (t:=x q) ⟨hx.1 q,hx.2 q⟩)).1
  apply coreWeight_lower D l w r _ t hA hA hk hz
  · intro x hx
    rw [input_write D T ss vv p q]
    have H := sw.observed_core hP _ (abs_entry_le p) _ hH ss (B.reads q++vv) hs.1 hs.2 i l geom hx
    exact H.arm_lower hb hc hbell hvel (hspan _ (geom.span_bound sw.margin w sw.lane_pos hx))
  · intro x hx
    rw [input_read D T ss vv p q]
    have H₁ : J*(P:ℝ) ≤ ((J*P+2*H:ℝ≥0):ℝ) := by push_cast; exact le_add_of_nonneg_right (by positivity)
    have Hpre := after_write sw hP hH ss hs p
    have htime : (duration (ss++B.writes p):ℝ)+i.val*P=r := by rw [show (duration (ss++B.writes p):ℝ)=(duration ss:ℝ)+H from start_write ss p]; rfl
    have H := sr.observed_core hP (fun z => sign (entries q z)) (fun _ => sign_bound _) _ H₁ (ss++B.writes p) vv Hpre.1 Hpre.2 i l geom (htime.symm ▸ hx)
    have hh := geom.span_bound sr.margin r sr.lane_pos hx
    have hT : 0 ≤ T := by linarith [sr.margin]
    apply H.arm_lower hb hc hbell (by linarith) (hspan _ ⟨hh.1,?_⟩)
    apply hh.2.trans
    have hp := mul_nonneg hT (D.width_pos 0 (Nat.zero_le _)).le
    norm_num; linarith
  · intro x hx
    have a := times sw w hx.1 (Fin.last (2*k))
    have b := times sr r hx.2 0
    rw [atLabel_last,show atLabel x.2 0=x.2 0 by simp [atLabel]]
    apply hdelay
    dsimp only [r,w,writeStart,readStart] at a b
    constructor <;> linarith [a.1,a.2,b.1,b.2]
  · intro x hx
    have h := times sr r hx.2 (Fin.last (2*k))
    rw [atLabel_last]
    apply hsmooth
    dsimp [r,readStart] at h
    constructor <;> linarith [h.1,h.2]

end PredictiveMemory.CubicExperiment.Calendar
