import PredictiveMemory.BUpperRecorderLaw

/-! Register addresses for coarse cells, two banks of short-lived detail,
and the permanent signed summaries of completed groups. -/
noncomputable section
open Set Metric MeasureTheory
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

/-- Store words in base four. Letters 1,2,3 denote time, positive input and
negative input. Word address zero is reserved for cell-entry moments. -/
def wordAddress : List (Fin 3) → ℕ
  | [] => 0
  | j::w => 4*wordAddress w+j.val+1

theorem wordAddress_lt (w : List (Fin 3)) : wordAddress w < 4^w.length := by
  induction w with
  | nil => norm_num [wordAddress]
  | cons j w ih => simp only [wordAddress,List.length_cons,pow_succ]; omega

abbrev WordAddress (q : ℕ) := Fin (4^q)

def parentAddress {q : ℕ} (k : WordAddress q) : WordAddress q := ⟨k.val/4,(Nat.div_le_self k.val 4).trans_lt k.isLt⟩

def addressLetter {q : ℕ} (k : WordAddress q) : Fin 3 := ⟨k.val%4-1,by omega⟩

def encodeWord {q : ℕ} (w : List (Fin 3)) (hw : w.length ≤ q) : WordAddress q :=
  ⟨wordAddress w,(wordAddress_lt w).trans_le (Nat.pow_le_pow_right (by norm_num) hw)⟩

theorem parentAddress_cons {q : ℕ} (j : Fin 3) (w : List (Fin 3)) (h : (j::w).length ≤ q) :
    parentAddress (encodeWord (j::w) h) = encodeWord w ((Nat.le_succ _).trans h) := by
  apply Fin.ext; simp only [parentAddress,encodeWord,wordAddress]; omega

theorem addressLetter_cons {q : ℕ} (j : Fin 3) (w : List (Fin 3)) (h : (j::w).length ≤ q) :
    addressLetter (encodeWord (j::w) h) = j := by
  apply Fin.ext; simp only [addressLetter,encodeWord,wordAddress]; omega

abbrev CoarseSlot (B : ℕ) := Fin 3 × Fin (2*B^2)
abbrev DetailSlot (B : ℕ) := Fin 3 × Fin (2*B)
abbrev SummarySlot (B : ℕ) := Fin 3 × Fin (2*B) × Bool

abbrev RegisterIndex (q B D : ℕ) := (CoarseSlot B × WordAddress q) ⊕
  (DetailSlot B × Fin D × WordAddress q) ⊕ (SummarySlot B × Fin D)

abbrev registerCount (q B D : ℕ) := Fintype.card (RegisterIndex q B D)

def registerAddress {q B D : ℕ} : RegisterIndex q B D ≃ Fin (registerCount q B D) := Fintype.equivFin _

/-- The extra one is the evolving clock. Each bank has `2 B²` permanent
coarse slots, `2 B` alternately reused detailed cells, and `2 B` pairs of
permanent signed moment vectors. All transfers use those counted vectors. -/
theorem register_count (q B D : ℕ) : registerCount q B D + 1 =
    1 + 6*B^2*4^q + 6*B*D*4^q + 12*B*D := by
  simp [registerCount,RegisterIndex,CoarseSlot,DetailSlot,SummarySlot,WordAddress]; ring

/-- The degree is fixed after choosing the requested exponent. At most D
modes are retained at each detail or transfer slot, with D linear in B. -/
theorem register_count_bound (q B D : ℕ) {C : ℝ} (hB : 1 ≤ B) (hD : (D:ℝ) ≤ C*B) :
    ((registerCount q B D+1:ℕ):ℝ) ≤ (1+6*(4:ℝ)^q+(6*(4:ℝ)^q+12)*C)*B^2 := by
  rw [register_count]
  push_cast
  have hh : (1:ℝ) ≤ (B:ℝ)^2 := by exact_mod_cast Nat.one_le_pow _ _ (by omega : 0 < B)
  have hprod := mul_le_mul_of_nonneg_left hD (show (0:ℝ) ≤ B by positivity)
  have hcalc := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 6*(4:ℝ)^q+12 by positivity)
  nlinarith only [hh,hcalc]

inductive RegisterSource (r D : ℕ) where
  | zero
  | one
  | previous (i : Fin r)
  | moment (k : Fin D)
  | transfer (i : Fin r)

def registerSource {q B D : ℕ} : RegisterIndex q B D → RegisterSource (registerCount q B D) D
  | .inl (j,w) => if w.val = 0 then .zero else if (parentAddress w).val = 0 then .one
      else .previous (registerAddress (.inl (j,parentAddress w)))
  | .inr (.inl (j,k,w)) => if (parentAddress w).val = 0 then .moment k
      else .previous (registerAddress (.inr (.inl (j,k,parentAddress w))))
  | .inr (.inr s) => .transfer (registerAddress (.inr (.inr s)))

def registerLetter {q B D : ℕ} : RegisterIndex q B D → Fin 3
  | .inl (_,w) => addressLetter w
  | .inr (.inl (_,_,w)) => addressLetter w
  | .inr (.inr _) => 0

end PredictiveMemory.Cubic
