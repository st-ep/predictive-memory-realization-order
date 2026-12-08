import PredictiveMemory.CubicReturnAsymptotics
import PredictiveMemory.BPhysicalReturnBudget

/-! The quadrature for the final exponential insertions uses degree N⁴.
Its polynomial-in-degree coefficient factors have log cost O(K log N);
the remaining factor charges the total retained spatial frequency once. -/
noncomputable section
open Filter Real
open scoped Topology
namespace PredictiveMemory.BPhysical.ReturnBudget.Asymptotic
open RootDetector

private def polyPrice (γ : ℝ) (N : ℕ) :=
  exp (32*((capacity (power γ N):ℕ):ℝ)*log N)

private theorem poly_price {γ v : ℝ} (hγ : 0 < γ) (hv : γ < v) : Price v (polyPrice γ) := by
  obtain ⟨C,cp,H⟩ := (Major.capacity hγ.le).log_mul hv
  refine ⟨32*C,by positivity,?_⟩
  filter_upwards [H] with N h
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (32:ℝ))]

private theorem quad_cost {γ : ℝ} (hγ : 0 < γ) (hg4 : γ < 4) :
    ∀ᶠ N : ℕ in atTop,
      let K := capacity (power γ N)
      let d := N^4
      (32768*((2*K:ℕ)+1:ℝ)*((d:ℝ)+1)*(2*d+1))^(2*K) ≤ polyPrice γ N ∧
      (2*K:ℕ)*((d:ℝ)+1)^(2*K) ≤ polyPrice γ N := by
  obtain ⟨C,_,cap⟩ := Major.capacity hγ.le
  filter_upwards [cap,dominates hg4 C zero_lt_one,eventually_ge_atTop 32768] with N c dom hn
  let K := capacity (power γ N)
  let d := N^4
  change _ ∧ _
  have np : (32768:ℝ) ≤ N := by exact_mod_cast hn
  have n1 : (1:ℝ) ≤ N := by linarith
  have n0 := zero_lt_one.trans_le n1
  have k0 : 0 < K := Nat.succ_pos _
  have k1 : (1:ℝ) ≤ K := by exact_mod_cast k0
  have k4 : (K:ℝ) ≤ (N:ℝ)^4 := by
    apply c.trans; simpa [power] using dom
  have d4 : (d:ℝ)=(N:ℝ)^4 := by norm_cast
  have four : 1 ≤ (N:ℝ)^4 := one_le_pow₀ n1
  have nn : 3*((N:ℝ)^4) ≤ (N:ℝ)^5 := by rw [show (N:ℝ)^5=N^4*N by ring]; nlinarith only [mul_le_mul_of_nonneg_left (show (3:ℝ) ≤ N by linarith) (pow_nonneg n0.le 4)]
  have k5 : ((2*K:ℕ)+1:ℝ) ≤ (N:ℝ)^5 := by push_cast; linarith only [k4,nn,four]
  have d5 : (d:ℝ)+1 ≤ (N:ℝ)^5 := by linarith only [d4,nn,four]
  have d5' : 2*(d:ℝ)+1 ≤ (N:ℝ)^5 := by linarith only [d4,nn,four]
  have base : 32768*((2*K:ℕ)+1:ℝ)*((d:ℝ)+1)*(2*d+1) ≤ (N:ℝ)^16 := by
    apply (mul_le_mul (mul_le_mul (mul_le_mul np k5 (by positivity) n0.le) d5 (by positivity) (by positivity)) d5' (by positivity) (by positivity)).trans_eq
    ring
  have main : ((N:ℝ)^16)^(2*K)=polyPrice γ N := by
    unfold polyPrice
    rw [show 32*(capacity (power γ N):ℝ)*log N = ((2*K:ℕ):ℝ)*((16:ℕ)*log (N:ℝ)) by push_cast; dsimp only [K]; ring,
      exp_nat_mul,exp_nat_mul,exp_log n0]
  refine ⟨(pow_le_pow_left₀ (by positivity) base (2*K)).trans_eq main,?_⟩
  have kl : ((2*K:ℕ):ℝ) ≤ (N:ℝ)^5 := by linarith only [k5]
  have d0 : 0 ≤ (d:ℝ)+1 := by positivity
  calc
    _ ≤ (N:ℝ)^5*((N:ℝ)^5)^(2*K) := mul_le_mul kl (pow_le_pow_left₀ d0 d5 (2*K)) (pow_nonneg d0 _) (by positivity)
    _ = (N:ℝ)^(5+5*(2*K)) := by rw [pow_add,pow_mul (N:ℝ) 5 (2*K)]
    _ ≤ (N:ℝ)^(16*(2*K)) := pow_le_pow_right₀ n1 (by omega)
    _ = _ := by rw [pow_mul,main]

theorem signed_budget {γ b : ℝ} (hγ : 0 < γ) (hγb : γ < b) (hg4 : γ < 4)
    (i : ℕ → Indices) (hO : ∀ N, (i N).outer=ceiling b N) (hd : ∀ N, (i N).signedDegree=N^4) :
    Price b (fun N => (i N).signedMass (capacity (power γ N))) ∧
      Decay 4 (fun N => (i N).signedError (capacity (power γ N))) := by
  have hcost : 0 ≤ MaskSpectrum.frequencyCost 6 := by unfold MaskSpectrum.frequencyCost; positivity
  have freq := ((Major.ceiling (hγ.trans hγb).le).scale hcost).exp
  have ph := (poly_price hγ hγb).mul freq (Eventually.of_forall fun _ => (exp_pos _).le)
  refine ⟨?_,?_⟩
  · obtain ⟨C,c,H⟩ := ph
    refine ⟨C,c,?_⟩
    filter_upwards [H,quad_cost hγ hg4] with N z q
    unfold Indices.signedMass
    rw [hO,hd]
    exact (mul_le_mul_of_nonneg_right q.1 (exp_pos _).le).trans z
  · let v := (γ+4)/2
    have lo : γ < v := by dsimp [v]; linarith
    have hi : v < 4 := by dsimp [v]; linarith
    have l2 := log_pos (by norm_num : (1:ℝ)<2)
    have dec := (Decay.of_exp l2).price_mul (a:=v) (b:=4) (poly_price hγ lo) hi (Eventually.of_forall (fun _ => (exp_pos _).le))
    obtain ⟨c,cp,H⟩ := dec
    refine ⟨c,cp,?_⟩
    filter_upwards [H,quad_cost hγ hg4] with N z q
    have eq : (1/2:ℝ)^(N^4)=exp (-log 2*power 4 N) := by
      rw [power,show (4:ℝ)=(4:ℕ) by norm_num,rpow_natCast,show -log 2*(N:ℝ)^4=((N^4:ℕ):ℝ)*(-log 2) by push_cast;ring,exp_nat_mul,exp_neg,exp_log (by norm_num : (0:ℝ)<2)]
      norm_num only [one_div]
    unfold Indices.signedError
    rw [hd,eq,mul_right_comm]
    exact (mul_le_mul_of_nonneg_right q.2 (exp_pos _).le).trans z

end PredictiveMemory.BPhysical.ReturnBudget.Asymptotic
