import PredictiveMemory.CubicBellTube
import PredictiveMemory.BPhysicalFilterForcing

/-! Finite sums of products with one real normalized analytic factor at each
label. Absolute coefficient mass is independent of the number of summands. -/
noncomputable section
open Finset Set
namespace PredictiveMemory.CubicExperiment.Separated
open BPhysical

def oneField : TubeFunction 2 1 :=
  ⟨fun _ => 1,fun _ => 1,differentiableOn_const _,by simp,by simp⟩

def productField (f g : TubeFunction 2 1) : TubeFunction 2 1 := (f.mul g).widen (by norm_num)

structure Expansion (ι : Type) where
  Atom : Type
  finite : Fintype Atom
  weight : Atom → ℝ
  field : Atom → ι → TubeFunction 2 1
attribute [instance] Expansion.finite

variable {ι : Type} [Fintype ι]

def Expansion.value (E : Expansion ι) (x : ι → State 2) :=
  ∑ a, E.weight a*∏ i,(E.field a i).val (x i)

def Expansion.mass (E : Expansion ι) := ∑ a, |E.weight a|

def Represents (f : (ι → State 2) → ℝ) (W : ℝ) : Prop :=
  ∃ E : Expansion ι, (∀ x, E.value x=f x) ∧ E.mass ≤ W

theorem Represents.mono {f : (ι → State 2) → ℝ} {W V : ℝ} (h : Represents f W) (le : W ≤ V) :
    Represents f V := by obtain ⟨E,hE,hW⟩ := h; exact ⟨E,hE,hW.trans le⟩

theorem Represents.nonneg {f : (ι → State 2) → ℝ} {W : ℝ} (h : Represents f W) : 0 ≤ W := by
  obtain ⟨E,_,hE⟩ := h
  exact (sum_nonneg fun i _ => abs_nonneg (E.weight i)).trans hE

theorem constant (c : ℝ) : Represents (ι:=ι) (fun _ => c) |c| := by
  let E : Expansion ι := ⟨Unit,inferInstance,fun _ => c,fun _ _ => oneField⟩
  exact ⟨E,fun x => by simp [Expansion.value,E,oneField],by simp [Expansion.mass,E]⟩

theorem at_label {G : ℝ} (f : TubeFunction 2 G) (hG : 0 < G) (i : ι) :
    Represents (fun x => f.val (x i)) G := by
  classical
  let field := (f.scaled G⁻¹).widen (show |G⁻¹| * G ≤ 1 by rw [abs_of_pos (inv_pos.mpr hG),inv_mul_cancel₀ hG.ne'])
  let E : Expansion ι := ⟨Unit,inferInstance,fun _ => G,fun _ j => if j=i then field else oneField⟩
  refine ⟨E,fun x => ?_,by simp [Expansion.mass,E,abs_of_pos hG]⟩
  change (∑ _ : Unit, G*∏ j, (if j=i then field else oneField).val (x j))=_
  have eq (j : ι) : (if j=i then field else oneField).val (x j) = if j=i then G⁻¹*f.val (x i) else 1 := by
    split_ifs with h
    · subst j; rfl
    · rfl
  simp [eq,hG.ne']

theorem sum {J : Type} [Fintype J] {f : J → (ι → State 2) → ℝ} {W : J → ℝ}
    (t : J → ℝ) (h : ∀ j, Represents (f j) (W j)) :
    Represents (fun x => ∑ j,t j*f j x) (∑ j,|t j| * W j) := by
  classical
  choose E val mass using h
  let R : Expansion ι := ⟨Σ j, (E j).Atom,inferInstance,fun a => t a.1*(E a.1).weight a.2,fun a => (E a.1).field a.2⟩
  refine ⟨R,fun x => ?_,?_⟩
  · simp only [Expansion.value,R,Fintype.sum_sigma] at *
    apply sum_congr rfl; intro j _
    rw [← val j x,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · simp only [Expansion.mass,R,Fintype.sum_sigma,abs_mul,← mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mass i) (abs_nonneg _)

theorem product {f g : (ι → State 2) → ℝ} {A B : ℝ} (h : Represents f A) (l : Represents g B) :
    Represents (fun x => f x*g x) (A*B) := by
  classical
  obtain ⟨E,ev,em⟩ := h
  obtain ⟨F,fv,fm⟩ := l
  let R : Expansion ι := ⟨E.Atom × F.Atom,inferInstance,fun a => E.weight a.1*F.weight a.2,
    fun a i => productField (E.field a.1 i) (F.field a.2 i)⟩
  refine ⟨R,fun x => ?_,?_⟩
  · change R.value x=f x*g x
    rw [← ev,← fv]
    simp only [Expansion.value,R,Fintype.sum_prod_type,productField,TubeFunction.widen,TubeFunction.mul,
      prod_mul_distrib,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
  · simp only [Expansion.mass,R,Fintype.sum_prod_type,abs_mul,← mul_sum,← sum_mul]
    exact mul_le_mul em fm (sum_nonneg fun _ _ => abs_nonneg _) ((sum_nonneg fun _ _ => abs_nonneg _).trans em)

theorem scale {f : (ι → State 2) → ℝ} {W : ℝ} (t : ℝ) (h : Represents f W) :
    Represents (fun x => t*f x) (|t| * W) := product (constant t) h

theorem add {f g : (ι → State 2) → ℝ} {A B : ℝ} (h : Represents f A) (l : Represents g B) :
    Represents (fun x => f x+g x) (A+B) := by
  let fn := fun b : Bool => if b then f else g
  let w := fun b : Bool => if b then A else B
  have hall (b : Bool) : Represents (fn b) (w b) := by cases b <;> first | exact h | exact l
  simpa [fn,w,add_comm] using sum (fun _ => 1) hall

theorem finite_product {J : Type} (s : Finset J) (f : J → (ι → State 2) → ℝ) (W : J → ℝ)
    (h : ∀ i ∈ s, Represents (f i) (W i)) :
    Represents (fun x => ∏ j ∈ s,f j x) (∏ j ∈ s,W j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (constant (ι:=ι) 1)
  | @insert a s ha ih =>
    simpa only [prod_insert ha] using product (h a (mem_insert_self a s)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem power {f : (ι → State 2) → ℝ} {W : ℝ} (h : Represents f W) (n : ℕ) :
    Represents (fun x => f x^n) (W^n) := by
  induction n with
  | zero => simpa using (constant (ι:=ι) 1)
  | succ n ih => simpa [pow_succ] using product ih h

end PredictiveMemory.CubicExperiment.Separated
