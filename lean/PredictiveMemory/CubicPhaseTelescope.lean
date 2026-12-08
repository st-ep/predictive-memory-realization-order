import PredictiveMemory.CubicPhaseParents
import PredictiveMemory.CubicPhaseTree
import PredictiveMemory.CubicRecentGates

noncomputable section
open Set Filter Real Finset
namespace PredictiveMemory.CubicExperiment.PhaseGate
open ScoreDesign
variable {a c A : ℝ} {s : Scales a} {N S : ℕ}
abbrev Site (k : ℕ) := Fin (k+1) × Fin (2*k+1)

def ideal (D : ScoreDesign s.k S) (u : Input 1) (l : Fin S) (x : ArmTimes s.k) (p : Site s.k) :=
  if 2*p.1.val ≤ p.2.val then D.bell (offset D u l x p.1 p.2 / D.width p.1) else 1

def replacement (F : Table s c A N) (D : ScoreDesign s.k S) (u : Input 1) (l : Fin S)
    (x : ArmTimes s.k) (p : Site s.k) : ℝ :=
  Fin.cases (ideal D u l x (0,p.2)) (fun j =>
    if 2*(j.val+1) ≤ p.2.val then (F.formula j).eval (shift D l j p.2) (atGate u x j p.2) else 1) p.1

theorem site_nonnegative (u : Input 1) (x : ArmTimes s.k) (hx : x ∈ armEvents s.k)
    (dur : atLabel x (2*s.k)-atLabel x 0 ≤ 1/1000) (lane : 3/100 ≤ velocity u (atLabel x 0))
    (j : Fin s.k) (q : Fin (2*s.k+1)) (i : Fin 5) : atGate u x j q i ∈ Icc (0:ℝ) 8 := by
  let r := idx (k:=s.k) (2*j.val) (by omega)
  let z := idx (k:=s.k) (2*j.val+1) (by omega)
  let t := idx (k:=s.k) (2*s.k) le_rfl
  have nn (i) := hx.1.trans (hx.2 i).1
  have ht : atLabel x (2*s.k)=x t := at_idx ..
  have tn : 0 ≤ atLabel x (2*s.k) := ht.symm ▸ nn t
  have b (h : Bool) (v : Fin (2*s.k+1)) : disp u h (atLabel x (2*s.k)) (x v) ∈ Icc (0:ℝ) 8 :=
    ⟨(disp_short u hx.1 dur (hx.2 v) lane h).1,
      (le_abs_self _).trans ((disp_bound u h tn (nn v)).trans (by norm_num))⟩
  rw [atGate,at_idx x (2*j.val) (by omega),at_idx x (2*j.val+1) (by omega)]
  fin_cases i <;> exact b _ _

private theorem small_product {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (f : ι → ℝ) (i : ι) {B E : ℝ} (hB : 1 ≤ B) (hb : ∀ j, |f j| ≤ B) (he : |f i| ≤ E) :
    |∏ j, f j| ≤ B^(Fintype.card ι)*E := by
  rw [Finset.abs_prod,← prod_erase_mul _ _ (mem_univ i)]
  apply mul_le_mul _ he (abs_nonneg _) (pow_nonneg (zero_le_one.trans hB) _)
  calc ∏ j ∈ univ.erase i, |f j| ≤ ∏ _ ∈ univ.erase i,B := prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => hb j)
       _ ≤ _ := by simp only [prod_const]; exact pow_le_pow_right₀ hB (card_erase_le ..)

/-- A failed parent gate is small in both products, since its own parent
is still good. The argument uses only finitely many levels at each scale. -/
theorem tree_comparison {k : ℕ} (good : ℕ → Prop) (f g : Site k → ℝ) {E : ℝ} (ep : 0 ≤ E)
    (hf : ∀ p, |f p| ≤ 32) (hg : ∀ p, |g p| ≤ 32)
    (same : ∀ q, f (0,q)=g (0,q))
    (close : ∀ (j : Fin k), good j → ∀ q, |f (j.succ,q)-g (j.succ,q)| ≤ 244*E)
    (fail : ∀ (j : Fin (k+1)), ¬good j → ∃ q, |g (j,q)| ≤ E) :
    |∏ p, f p-∏ p,g p| ≤ (2*33^(Fintype.card (Site k))*245)*E := by
  classical
  by_cases h : ∀ j ≤ k, good j
  · have err (p : Site k) : |f p-g p| ≤ 244*E := by
      obtain ⟨j,q⟩ := p
      refine Fin.cases ?_ (fun j => close j (h j j.isLt.le) q) j
      rw [same,sub_self,abs_zero]
      positivity
    have cp := ScoreDesign.prod_change univ f g (by norm_num : (0:ℝ) ≤ 32) (mul_nonneg (by norm_num) ep) hf hg err
    simp only [card_univ] at cp
    norm_num only [show (32:ℝ)+1=33 by norm_num] at cp
    exact cp.trans (by nlinarith only [mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 33) (Fintype.card (Site k))) ep])
  · push_neg at h
    let i := Nat.find h
    have hi : i ≤ k ∧ ¬good i := Nat.find_spec h
    let p : Fin (k+1) := ⟨i,by omega⟩
    obtain ⟨q,hq⟩ := fail p hi.2
    have small : |f (p,q)| ≤ 245*E := by
      by_cases zero : i=0
      · have eq : p=0 := Fin.ext zero
        rw [eq,same,← eq]; linarith only [hq,ep]
      · let prev : Fin k := ⟨i-1,by omega⟩
        have prev_lt : (prev:ℕ) < i := by dsimp [prev]; omega
        have prev_good : good prev := by
          by_contra bad
          exact Nat.find_min h prev_lt ⟨prev.isLt.le,bad⟩
        have eq : prev.succ=p := Fin.ext (by dsimp [prev,p]; omega)
        have hp := close prev prev_good q
        rw [eq] at hp
        have tri := abs_sub_le (f (p,q)) (g (p,q)) 0
        simp only [sub_zero] at tri
        linarith only [hp,hq,tri]
    have sf (v : Site k → ℝ) (hh : ∀ p, |v p| ≤ 32) (he : |v (p,q)| ≤ 245*E) :=
      small_product v (p,q) (by norm_num : (1:ℝ) ≤ 33) (fun p => (hh p).trans (by norm_num)) he
    have b₁ := sf f hf small
    have b₂ := sf g hg (hq.trans (by linarith only [ep] : E ≤ 245*E))
    apply (abs_sub ..).trans ((add_le_add b₁ b₂).trans_eq (by ring))

theorem Table.short_product (F : Table s c A N) (D : ScoreDesign s.k S) (u : Input 1) (l : Fin S)
    (x : ArmTimes s.k) (hx : x ∈ armEvents s.k) (g : TreeGeometry D l (Packing.margin N))
    (hT : 1 ≤ Packing.margin N) (width : D.width=Packing.width s N)
    (bell : D.bell=SpatialBell.value c s.β₀ (N^3))
    (tail : ∀ z, Packing.margin N ≤ |z| → D.bell z ≤ (N:ℝ)^(-A))
    (size : ∀ j : Fin s.k, 21*Packing.margin N*D.width j ≤ 1)
    (dur : atLabel x (2*s.k)-atLabel x 0 ≤ 1/1000) (lane : 3/100 ≤ velocity u (atLabel x 0)) :
    |(∏ p, replacement F D u l x p)-∏ p,ideal D u l x p| ≤
      (2*33^(Fintype.card (Site s.k))*245)*(N:ℝ)^(-A) := by
  let T := Packing.margin N
  have ep := rpow_nonneg (Nat.cast_nonneg N) (-A)
  have ig (p : Site s.k) : |ideal D u l x p| ≤ 1 := by
    rw [ideal]; split
    · rw [bell,abs_of_nonneg (SpatialBell.range_value ..).1]; exact (SpatialBell.range_value ..).2
    · norm_num
  apply tree_comparison (Good D u l x T) (replacement F D u l x) (ideal D u l x) ep _ (fun p => (ig p).trans (by norm_num)) (fun _ => rfl) _ _
  · rintro ⟨i,q⟩
    refine Fin.cases ((ig (0,q)).trans (by norm_num)) (fun j => ?_) i
    simp only [replacement,Fin.cases_succ]
    split
    · apply ((F.formula j).abs_eval _ _ (fun _ => 2) (fun i t => F.bounded j i t _
        (site_nonnegative u x hx dur lane j q t))).trans
      norm_num
    · norm_num
  · intro j good q
    simp only [replacement,Fin.cases_succ,ideal,Fin.val_succ]
    split_ifs with test
    · have eq := offset_argument D l u x (F.formula j) (F.coefficients j) j q
      have tw := parent_window D l u g hT x hx j q test good dur lane
      have e := F.short j (atGate u x j q) (shift D l j q)
        (site_nonnegative u x hx dur lane j q) (fun i => width ▸ (tw i).2)
        (eq.symm ▸ offset_bound D l u g hT x hx j q test (size j))
      rw [eq] at e
      simpa only [bell,width,Fin.val_succ,show (3^5+1:ℝ)=244 by norm_num] using e
    · rw [sub_self,abs_zero]; positivity
  · intro j bad
    unfold Good at bad
    push_neg at bad
    obtain ⟨q,elig,large⟩ := bad
    refine ⟨q,?_⟩
    rw [ideal,if_pos elig,abs_of_nonneg (bell ▸ (SpatialBell.range_value ..).1)]
    apply tail
    have wp := D.width_pos j (by omega)
    rw [abs_div,abs_of_pos wp,le_div_iff₀ wp]
    exact (mul_le_mul_of_nonneg_right (by dsimp [T]; nlinarith only [mul_nonneg (sub_nonneg.mpr hT) (zero_le_one.trans hT)] : Packing.margin N ≤ T^2) wp.le).trans large.le

end PredictiveMemory.CubicExperiment.PhaseGate
