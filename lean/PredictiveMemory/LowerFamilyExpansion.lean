import PredictiveMemory.LowerFamilyWords
import Mathlib.Algebra.BigOperators.Ring.List

/-! Explicit expansion into the two allowed ordered pulse derivations. Absolute
coefficients are counted before combining duplicate words. -/
noncomputable section
namespace PredictiveMemory.LowerFamily.LieExpr

abbrev Term := ℝ × List Bool

def rescale (c : ℝ) (xs : List Term) : List Term := xs.map (fun a => (c*a.1,a.2))

private def cat (a : Term) (xs : List Term) : List Term := xs.map (fun b => (a.1*b.1,a.2++b.2))

def times (xs ys : List Term) : List Term := xs.flatMap (fun a => cat a ys)

def expand : LieExpr → List Term
  | drift => [(1/2,[true]),(1/2,[false])]
  | input => [(4,[true]),(-4,[false])]
  | add a b => a.expand ++ b.expand
  | scale c a => rescale c a.expand
  | comm a b => times a.expand b.expand ++ rescale (-1) (times b.expand a.expand)

def weight (xs : List Term) : ℝ := (xs.map (fun a => |a.1|)).sum

private theorem weight_append (xs ys : List Term) : weight (xs++ys) = weight xs+weight ys := by simp [weight]

private theorem weight_scale (c : ℝ) (xs : List Term) : weight (rescale c xs) = |c| *weight xs := by
  simp [weight,rescale,List.map_map,Function.comp_def,abs_mul,List.sum_map_mul_left]

private theorem weight_cat (a : Term) (xs : List Term) : weight (cat a xs) = |a.1| *weight xs := by
  simp [weight,cat,List.map_map,Function.comp_def,abs_mul,List.sum_map_mul_left]

private theorem weight_times (xs ys : List Term) : weight (times xs ys) = weight xs*weight ys := by
  induction xs with
  | nil => simp [times,weight]
  | cons x xs ih => rw [show times (x::xs) ys=cat x ys++times xs ys from rfl,weight_append,weight_cat,ih]; simp [weight,add_mul]

theorem expand_cost (a : LieExpr) : weight a.expand = a.cost := by
  induction a with
  | drift | input => norm_num [expand,weight,cost]
  | add a b ha hb => simp [expand,weight_append,ha,hb,cost]
  | scale c a ha => simp [expand,weight_scale,ha,cost]
  | comm a b ha hb => simp [expand,weight_append,weight_times,weight_scale,ha,hb,cost]; ring

private theorem len_scale {c : ℝ} {xs : List Term} {a : Term} {B : ℕ} (hs : ∀ w ∈ xs, w.2.length≤B)
    (ha : a ∈ rescale c xs) : a.2.length ≤ B := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha; exact hs w hw

private theorem len_times {xs ys : List Term} {a : Term} {B C : ℕ} (hx : ∀ w ∈ xs, w.2.length≤B)
    (hy : ∀ w ∈ ys, w.2.length≤C) (ha : a ∈ times xs ys) : a.2.length ≤ B+C := by
  obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp ha; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  exact List.length_append.trans_le (Nat.add_le_add (hx _ hp) (hy _ hq))

theorem expand_length (a : LieExpr) : ∀ w ∈ a.expand, w.2.length ≤ a.length := by
  induction a with
  | drift | input => intro w hw; simp [expand] at hw; rcases hw with rfl|rfl <;> simp [length]
  | add a b ha hb => intro w hw; rcases List.mem_append.mp hw with h|h
                     · exact (ha w h).trans (le_max_left ..)
                     · exact (hb w h).trans (le_max_right ..)
  | scale c a ha => intro w hw; exact len_scale ha hw
  | comm a b ha hb => intro w hw; rcases List.mem_append.mp hw with h|h
                      · exact len_times ha hb h
                      · simpa [length,Nat.add_comm] using len_scale (fun w hw => len_times hb ha hw) h

variable {R : Type*} [Ring R] [Algebra ℝ R]

def interpret (Q : Bool → R) : LieExpr → R
  | drift => (1/2:ℝ) • Q true + (1/2:ℝ) • Q false
  | input => (4:ℝ) • Q true + (-4:ℝ) • Q false
  | add a b => interpret Q a + interpret Q b
  | scale c a => c • interpret Q a
  | comm a b => interpret Q a * interpret Q b - interpret Q b * interpret Q a

def wordValue (Q : Bool → R) (w : List Bool) : R := (w.map Q).prod

def termsValue (Q : Bool → R) (xs : List Term) : R := (xs.map fun a => a.1 • wordValue Q a.2).sum

theorem terms_append (Q : Bool → R) (xs ys : List Term) : termsValue Q (xs++ys) = termsValue Q xs+termsValue Q ys := by simp [termsValue]

theorem terms_scale (Q : Bool → R) (c : ℝ) (xs : List Term) : termsValue Q (rescale c xs) = c • termsValue Q xs := by
  induction xs with
  | nil => simp [rescale,termsValue]
  | cons x xs ih => simpa [rescale,termsValue,List.map_map,Function.comp_def,smul_add,mul_smul] using congrArg (c • (x.1 • wordValue Q x.2) + ·) ih

private theorem terms_cat (Q : Bool → R) (a : Term) (xs : List Term) : termsValue Q (cat a xs) =
    (a.1 • wordValue Q a.2)*termsValue Q xs := by
  induction xs with
  | nil => simp [cat,termsValue]
  | cons x xs ih => simp only [cat,termsValue,List.map_cons,List.sum_cons,wordValue,List.map_append,List.prod_append,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul] at *; rw [ih,mul_comm a.1 x.1]

theorem terms_times (Q : Bool → R) (xs ys : List Term) : termsValue Q (times xs ys) = termsValue Q xs*termsValue Q ys := by
  induction xs with
  | nil => simp [times,termsValue]
  | cons x xs ih => rw [show times (x::xs) ys=cat x ys++times xs ys from rfl,terms_append,terms_cat,ih]; simp [termsValue,add_mul]

/-- Works in particular for endomorphisms acting on the actual polynomial observables. -/
theorem realize_expansion (Q : Bool → R) (a : LieExpr) : termsValue Q a.expand = interpret Q a := by
  induction a with
  | drift | input => simp [expand,termsValue,wordValue,interpret]
  | add a b ha hb => simp [expand,interpret,terms_append,ha,hb]
  | scale c a ha => simp [expand,interpret,terms_scale,ha]
  | comm a b ha hb => simp [expand,interpret,terms_append,terms_scale,terms_times,ha,hb,sub_eq_add_neg]

/-- Products of selectors use the same finite real combination on every plant in the family. -/
def products : List LieExpr → List Term
  | [] => [(1,[])]
  | a::as => times a.expand (products as)

theorem products_cost (as : List LieExpr) : weight (products as) = (as.map cost).prod := by
  induction as with
  | nil => simp [products,weight]
  | cons a as ih => simp [products,weight_times,expand_cost,ih]

theorem products_length (as : List LieExpr) : ∀ w ∈ products as, w.2.length ≤ (as.map length).sum := by
  induction as with
  | nil => intro w hw; simp [products] at hw; subst w; simp
  | cons a as ih => intro w hw; exact len_times (expand_length a) ih hw

theorem products_value (Q : Bool → R) (as : List LieExpr) :
    termsValue Q (products as) = (as.map (interpret Q)).prod := by
  induction as with
  | nil => simp [products,termsValue,wordValue]
  | cons a as ih => simp [products,terms_times,realize_expansion,ih]

end PredictiveMemory.LowerFamily.LieExpr
