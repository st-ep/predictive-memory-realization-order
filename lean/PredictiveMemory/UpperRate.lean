import PredictiveMemory.UpperBudget
import PredictiveMemory.UpperOnline

/-! The uniform online upper bound of Theorem A, with every register in the
clocked matrix recorder included, independently of the population size. -/

noncomputable section
open Real Filter
open scoped Topology
namespace PredictiveMemory.Upper

theorem uniform_online_bound {n : ℕ} (hn : 0<n) (m : ℕ) : UniformOnlineBound n m := by
  apply uniform_of_tail hn
  filter_upwards [physical_error_budget hn m,eventually_ge_atTop (1:ℝ)] with L hbudget hL
  intro P
  obtain ⟨hH,hδ,hM⟩ := schedule_positive (n:=n) hL
  let p := degree n L
  let η := (localConstant n m*Δ n L)^(p+1)
  have hη : 0≤η := by dsimp [η,localConstant]; positivity
  let S := matrixBlockScheme n m p hδ.le
  have hfeas := S.online P hH hδ hM hη (by positivity : 0<exp (-L)/2)
  have hok : OnlineFeasible P (exp (-L)) ((3*M n L)*MatrixRecord.size (Feature n m p)+1) :=
    hfeas.mono (by dsimp [localConstant,η,p] at hbudget ⊢; linarith only [hbudget])
  have hord : onlineOrder P (exp (-L)) ≤ (((3*M n L)*MatrixRecord.size (Feature n m p)+1:ℕ):ENat) :=
    sInf_le ⟨_,hok,rfl⟩
  apply hord.trans (ENat.coe_le_coe.mpr ?_)
  change (3*M n L)*MatrixRecord.size (Feature n m p)+1 ≤ 1+3*M n L*(n+(monomials n m (2*p)).card)^2
  rw [Nat.add_comm 1]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (scheme_dim_bound n m p)) 1

end PredictiveMemory.Upper
