import PredictiveMemory.BExperimentBankVisits
import PredictiveMemory.BExperimentBankTails

/-! The actual ideal arm on a single moving pass. If all deepest gates
survive, induction recovers every absolute spatial reference; the whole
signed arm is a nonnegative multiple of the bin value. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped BigOperators
namespace PredictiveMemory.CubicExperiment.ScoreDesign
open Calendar
variable {k S : ℕ}

private theorem abs_scale_of_gate {b : ℝ → ℝ} {T w z δ : ℝ} (hw : 0 < w)
    (ht : ∀ x, T ≤ |x| → b x ≤ δ) (h : δ < b (z/w)) : |z| ≤ T*w := by
  have hu : |z/w| < T := lt_of_not_ge (fun hp => (ht _ hp).not_gt h)
  rw [abs_div,abs_of_pos hw,div_lt_iff₀ hw] at hu; exact hu.le

theorem selected_gate (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lane : ℝ) (x : ArmTimes k)
    {T δ : ℝ} (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1)
    (hsp : ∀ z, T ≤ |z| → D.bell z ≤ δ)
    (hve : ∀ z, 1/1000 ≤ |z-lane| → D.bell ((z-lane)/D.velocityWidth) ≤ δ)
    (q : Fin (2*k+1)) (hgate : δ < D.lastGate u l lane q x) :
    |position u (x q)-D.lastCenter u l q x| ≤ T*D.width (q.val/2) ∧ |velocity u (x q)-lane| < 1/1000 := by
  unfold lastGate at hgate
  have h₁ := hgate.trans_le (mul_le_of_le_one_right (hB _).1 (hB _).2)
  have h₂ := hgate.trans_le (mul_le_of_le_one_left (hB _).1 (hB _).2)
  exact ⟨abs_scale_of_gate (D.width_pos _ (level_le q)) hsp h₁,lt_of_not_ge (fun h => (hve _ h).not_gt h₂)⟩

private theorem label_nonneg (D : ScoreDesign k S) (u : Input 1) (l : Fin S) (lane : ℝ) (x : ArmTimes k)
    (hB : ∀ z, 0 ≤ D.bell z) (q : Fin (2*k+1)) (hv : 0 ≤ velocity u (x q)) : 0 ≤ D.label u l lane x q := by
  unfold label
  apply mul_nonneg (mul_nonneg (mul_nonneg (hB _) (hB _)) (Finset.prod_nonneg (fun _ _ => by split_ifs <;> first | exact hB _ | norm_num))) _
  split_ifs <;> positivity

/-- Every surviving time on the same actual cycle has the exact intended
orientation, including unsaturated entries and the two compensation pulses. -/
theorem oriented_arm {D : ScoreDesign k S} {T lo root lane δ : ℝ} (s : OuterSettings D T lo root lane)
    (hlane : 1/1000 ≤ lane) (v : Fin S → ℝ) (hv : ∀ l, |v l| ≤ 1) (u : Input 1) (l : Fin S)
    (x : ArmTimes k) (start : ℝ) (hB : ∀ z, D.bell z ∈ Icc (0:ℝ) 1)
    (hsp : ∀ z, T ≤ |z| → D.bell z ≤ δ)
    (hve : ∀ z, 1/1000 ≤ |z-lane| → D.bell ((z-lane)/D.velocityWidth) ≤ δ)
    (hgate : ∀ q, δ < D.lastGate u l lane q x)
    (hphysical : ∀ q, position u (x q)=(localPass D T lane v).displacement (x q-start) ∧
      velocity u (x q)=(localPass D T lane v).speed (x q-start)/2)
    (hmark : terminalMark u (atLabel x (2*k))=(localPass D T lane v).acceleration (atLabel x (2*k)-start)) :
    ∃ b : ℝ, 0 ≤ b ∧ D.arm u l lane x*terminalMark u (atLabel x (2*k))=b*v l := by
  let P := localPass D T lane v
  have gate (q) := D.selected_gate u l lane x hB hsp hve q (hgate q)
  have vel (q) : 0 < velocity u (x q) := by linarith [(abs_lt.mp (gate q).2).1]
  have speed (q) : 0 < P.speed (x q-start) := by
    have h := vel q; rw [(hphysical q).2] at h; exact (div_pos_iff_of_pos_right (by norm_num)).mp h
  let num (q : Fin (2*k+1)) (j : ℕ) := q.val=2*j
  let odd (q : Fin (2*k+1)) (j : ℕ) := q.val=2*j+1
  let good (q : Fin (2*k+1)) := (∀ j : Fin k, num q j → position u (x q)+velocity u (x q)=D.marker l j+lane) ∧
    (∀ j : Fin k, odd q j → velocity u (x q)=lane) ∧
    (q.val=2*k → P.acceleration (x q-start)=0 ∨ P.acceleration (x q-start)=v l/10)
  have coord {q : Fin (2*k+1)} : atLabel x q.val=x q := by
    apply congrArg x; apply Fin.ext; exact Nat.mod_eq_of_lt q.isLt
  have allgood (q : Fin (2*k+1)) : good q := by
    refine wellFounded_lt.induction q ?_
    · intro q ih
      have e : D.lastCenter u l q x=D.center l (q.val/2) q := by
        unfold lastCenter
        split_ifs with hq
        · rw [show q.val/2=0 by omega]
        · let j : Fin k := ⟨q.val/2-1,by omega⟩
          let r : Fin (2*k+1) := ⟨2*j.val,by omega⟩
          let z : Fin (2*k+1) := ⟨2*j.val+1,by omega⟩
          have hr : r < q := by change 2*(q.val/2-1)<q.val; omega
          have hz : z < q := by change 2*(q.val/2-1)+1<q.val; omega
          have H₁ := (ih r hr).1 j rfl
          have H₂ := (ih z hz).2.1 j rfl
          have h₁ : atLabel x (2*(q.val/2-1))=x r := coord (q:=r)
          have h₂ : atLabel x (2*(q.val/2-1)+1)=x z := coord (q:=z)
          dsimp only
          rw [h₁,h₂,H₁,H₂,show q.val/2-1+1=q.val/2 by omega]
          change D.marker l j+lane-lane+(D.center l (q.val/2) q-D.marker l j)=_; ring
      have bound := (gate q).1
      rw [e,(hphysical q).1] at bound
      refine ⟨?_,?_,?_⟩
      · intro j h
        change q.val=2*j.val at h
        have eq : D.center l (q.val/2) q=D.marker l j := by rw [show q.val/2=j.val by omega]; simp [ScoreDesign.center,j.isLt.ne,h]
        rw [eq,show q.val/2=j.val by omega] at bound
        rw [(hphysical q).1,(hphysical q).2]; exact s.marker_visit v hv l j bound (speed q)
      · intro j h
        change q.val=2*j.val+1 at h
        have eq : D.center l (q.val/2) q=D.bridge l j := by rw [show q.val/2=j.val by omega]; simp [ScoreDesign.center,j.isLt.ne,h]
        rw [eq,show q.val/2=j.val by omega] at bound
        rw [(hphysical q).2]; exact s.bridge_visit v hv l j bound (speed q)
      · intro h
        have eq : D.center l (q.val/2) q=D.daughter l k := by simp [ScoreDesign.center,h]
        rw [eq,show q.val/2=k by omega] at bound
        exact s.leaf_visit v hv l bound (speed q)
  have nonneg : 0 ≤ D.arm u l lane x := mul_nonneg (abs_nonneg _) (Finset.prod_nonneg
    (fun q _ => label_nonneg D u l lane x (fun z => (hB z).1) q (vel q).le))
  let last := Fin.last (2*k)
  have ht : atLabel x (2*k)=x last := coord (q:=last)
  rw [ht] at hmark ⊢
  rcases (allgood last).2.2 rfl with h|h
  · exact ⟨0,le_rfl,by rw [hmark,h]; ring⟩
  · exact ⟨D.arm u l lane x/10,by positivity,by rw [hmark,h]; ring⟩

end PredictiveMemory.CubicExperiment.ScoreDesign
