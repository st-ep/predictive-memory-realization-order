import PredictiveMemory.BPhysicalReturnRow

/-! Composition of signed physical return tables. The number of rows can
depend freely on the root and scale; only their absolute weight sum enters. -/
noncomputable section
open Real Finset
namespace PredictiveMemory.BPhysical.ReturnRows

def mix {I : Type} [Fintype I] (w : I → ℝ) (P : I → Table) : Table where
  Terms := (i : I) × (P i).Terms
  weight j := w j.1*(P j.1).weight j.2
  row j := (P j.1).row j.2

theorem mix_mass {I : Type} [Fintype I] (w : I → ℝ) (P : I → Table) :
    (mix w P).mass = ∑ i, |w i| *(P i).mass := by
  unfold Table.mass mix
  classical
  rw [Fintype.sum_sigma]; simp only [abs_mul,mul_sum]

theorem mix_eval {I : Type} [Fintype I] (w : I → ℝ) (P : I → Table) (u : Input 1) (a b : Bool → ℝ) :
    (mix w P).eval u a b = ∑ i, w i*(P i).eval u a b := by
  unfold Table.eval mix
  classical
  rw [Fintype.sum_sigma]; simp only [mul_assoc,mul_sum]

theorem mass_mix_le {I : Type} [Fintype I] (w : I → ℝ) (P : I → Table) {A B : ℝ}
    (hw : (∑ i, |w i|) ≤ A) (hB : 0 ≤ B) (hp : ∀ i, (P i).mass ≤ B) : (mix w P).mass ≤ A*B := by
  rw [mix_mass]
  calc
    _ ≤ ∑ i, |w i| *B := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hp i) (abs_nonneg _))
    _ ≤ _ := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right hw hB

theorem sum_error {I : Type} [Fintype I] (w F G : I → ℝ) {A E : ℝ}
    (hw : (∑ i, |w i|) ≤ A) (hE : 0 ≤ E) (he : ∀ i, |F i-G i| ≤ E) :
    |(∑ i,w i*F i)-∑ i,w i*G i| ≤ A*E := by
  rw [←sum_sub_distrib]
  simp_rw [←mul_sub]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i, |w i| *E := sum_le_sum (fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _))
    _ ≤ _ := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right hw hE

end PredictiveMemory.BPhysical.ReturnRows
