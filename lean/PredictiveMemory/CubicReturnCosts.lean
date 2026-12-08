import PredictiveMemory.CubicReturnAsymptotics
import PredictiveMemory.BPhysicalReturnBudget
noncomputable section
open Real Filter
namespace PredictiveMemory.BPhysical.ReturnBudget
open Asymptotic

def horizon (N : ℕ) := (N:ℝ)^2
def cap (γ : ℝ) (N : ℕ) := RootDetector.capacity (power γ N)

theorem const_pow_cost {a : ℝ} {k : ℕ → ℕ} (h : Major a (fun N => (k N:ℝ))) {M : ℝ} (hm : 1 ≤ M) :
    Price a (fun N => M^(k N)) := by
  have e := (h.scale (log_nonneg hm)).exp
  simpa only [mul_comm (log M),exp_nat_mul,exp_log (zero_lt_one.trans_le hm)] using e

theorem horizon_cost {γ b : ℝ} (hγ : 0 ≤ γ) (gb : γ < b) :
    Price b (fun N => horizon N^(2*cap γ N)) := by
  have e := (((Major.capacity hγ).log_mul gb).scale (show 0 ≤ (4:ℝ) by norm_num)).exp
  obtain ⟨C,c,H⟩ := e; refine ⟨C,c,?_⟩
  filter_upwards [H,eventually_ge_atTop 1] with N h n
  have np : 0 < (N:ℝ) := by exact_mod_cast n
  have eq : horizon N^(2*cap γ N)=exp (4*((cap γ N:ℝ)*log N)) := by
    rw [show 4*((cap γ N:ℝ)*log N)=((2*cap γ N:ℕ):ℝ)*(2*log N) by push_cast; ring,exp_nat_mul,
      show exp (2*log (N:ℝ))=(N:ℝ)^2 by rw [show (2:ℝ)=(2:ℕ) by norm_num,exp_nat_mul,exp_log np]]
    rfl
  exact eq.le.trans h

theorem norm_cost {γ b : ℝ} (hγ : 0 ≤ γ) (gb : γ < b) {C : ℝ} (hc : 0 ≤ C) :
    Price b (fun N => horizon N^(2*cap γ N)*exp (C*(ceiling b N:ℝ))) :=
  (horizon_cost hγ gb).mul (((Major.ceiling (hγ.trans gb.le)).scale hc).exp) (Eventually.of_forall fun _ => (exp_pos _).le)

theorem cutoff_tail {a β ν : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ β) (hv : β ≤ ν) {c : ℝ} (hc : 0 < c)
    {k : ℕ → ℕ} (hk : ∀ N, ceiling a N ≤ k N) :
    Decay (a*β) (fun N => exp (-c*(k N:ℝ)^ν)) := by
  apply (Decay.of_exp (a:=a*β) hc).mono
  filter_upwards [eventually_ge_atTop 1] with N n
  have n1 : 1 ≤ (N:ℝ) := by exact_mod_cast n
  have np := zero_lt_one.trans_le n1
  have p := (Nat.le_ceil (power a N)).trans (Nat.cast_le.mpr (hk N) : (ceiling a N:ℝ) ≤ (k N:ℝ))
  have k1 := (one_le_rpow n1 ha).trans p
  have q := (rpow_le_rpow (power_nonneg ..) p hb).trans (rpow_le_rpow_of_exponent_le k1 hv)
  rw [power,rpow_mul np.le] at ⊢
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left q (neg_nonpos.mpr hc.le))

theorem geom_tail {a : ℝ} {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1) :
    Decay a (fun N => x^(ceiling a N+1)) := by
  let y := (x+1)/2
  have y0 : 0 < y := by dsimp [y]; linarith only [hx.1]
  have y1 : y < 1 := by dsimp [y]; linarith only [hx.2]
  have xy : x ≤ y := by dsimp [y]; linarith only [hx.2]
  have ly := log_neg y0 y1
  refine ⟨-log y,neg_pos.mpr ly,Eventually.of_forall fun N => ?_⟩
  apply (pow_le_pow_left₀ hx.1 xy _).trans
  rw [show y^(ceiling a N+1) = exp (log y*((ceiling a N:ℝ)+1)) by
    rw [mul_comm,←Nat.cast_add_one,exp_nat_mul,exp_log y0],neg_neg]
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left ((Nat.le_ceil _).trans (by linarith : (ceiling a N:ℝ) ≤ (ceiling a N:ℝ)+1)) ly.le

theorem major_cap_mul {γ : ℝ} (hγ : 0 ≤ γ) (d : ℕ) : Major γ (fun N => ((d*cap γ N:ℕ):ℝ)) := by
  simpa only [Nat.cast_mul,cap] using (Major.capacity hγ).scale (Nat.cast_nonneg (α:=ℝ) d)

theorem mask_cost {γ : ℝ} (hγ : 0 ≤ γ) {M : ℝ} (hM : 1 ≤ M) :
    Price γ (fun N => Indices.maskMass (cap γ N) M) := by
  have k := Price.of_major ((Major.capacity hγ).add (Major.const hγ 1))
  have p := const_pow_cost (major_cap_mul hγ 4) hM
  have nn (N) : 0 ≤ (RootDetector.capacity (power γ N):ℝ)+1 := by positivity
  simpa only [Indices.maskMass,pow_two,cap] using
    (k.mul k (Eventually.of_forall nn)).mul p (Eventually.of_forall fun _ => pow_nonneg (zero_le_one.trans hM) _)

end PredictiveMemory.BPhysical.ReturnBudget
