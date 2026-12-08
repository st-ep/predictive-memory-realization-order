import PredictiveMemory.CubicExponents
import PredictiveMemory.BPhysicalRootDetector

noncomputable section
open Real Filter
namespace PredictiveMemory.BPhysical.ReturnBudget.Asymptotic

def power (a : ℝ) (N : ℕ) := (N:ℝ)^a
def Major (a : ℝ) (f : ℕ → ℝ) := ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, f N ≤ C*power a N
def Price (a : ℝ) (f : ℕ → ℝ) := ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, f N ≤ exp (C*power a N)
def Decay (a : ℝ) (f : ℕ → ℝ) := ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, f N ≤ exp (-c*power a N)

theorem power_nonneg (a : ℝ) (N : ℕ) : 0 ≤ power a N := rpow_nonneg (Nat.cast_nonneg N) _

theorem dominates {a b : ℝ} (h : a < b) (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, C*power a N ≤ c*power b N := by
  have gr := ((tendsto_rpow_atTop (sub_pos.mpr h)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (C/c)
  filter_upwards [gr,eventually_ge_atTop 1] with N hg hN
  have np : 0 < (N:ℝ) := by exact_mod_cast hN
  change C/c ≤ (N:ℝ)^(b-a) at hg
  have hz := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hg) (rpow_nonneg np.le a)
  dsimp [power]; calc
    _ ≤ _ := hz
    _ = _ := by rw [mul_right_comm _ c,mul_comm _ c,←rpow_add np,sub_add_cancel]

theorem Major.identity (a : ℝ) : Major a (power a) :=
  ⟨1,zero_lt_one,Eventually.of_forall (by simp)⟩

theorem Major.const {a : ℝ} (ha : 0 ≤ a) (c : ℝ) : Major a (fun _ => c) := by
  refine ⟨|c|+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have n1 : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  exact (le_abs_self c).trans ((by linarith : |c| ≤ |c|+1).trans (le_mul_of_one_le_right (by positivity) (one_le_rpow n1 ha)))

theorem Major.add {a : ℝ} {f g : ℕ → ℝ} (hf : Major a f) (hg : Major a g) : Major a (fun N => f N+g N) := by
  obtain ⟨C,c,h⟩ := hf; obtain ⟨D,d,k⟩ := hg
  refine ⟨C+D,by positivity,?_⟩; filter_upwards [h,k] with N h k
  rw [add_mul]; exact add_le_add h k

theorem Major.scale {a : ℝ} {f : ℕ → ℝ} (hf : Major a f) {c : ℝ} (hc : 0 ≤ c) : Major a (fun N => c*f N) := by
  obtain ⟨C,c0,h⟩ := hf
  refine ⟨c*C+1,by positivity,?_⟩
  filter_upwards [h] with N h
  exact (mul_le_mul_of_nonneg_left h hc).trans (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (power_nonneg ..))

theorem Major.mono {a : ℝ} {f g : ℕ → ℝ} (h : Major a g) (le : ∀ᶠ N : ℕ in atTop, f N ≤ g N) : Major a f := by
  obtain ⟨C,c,H⟩ := h; refine ⟨C,c,?_⟩; filter_upwards [H,le] with N H le; exact le.trans H

theorem Major.raise {a b : ℝ} {f : ℕ → ℝ} (h : Major a f) (ab : a < b) : Major b f := by
  obtain ⟨C,c,H⟩ := h; refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [H,dominates ab C zero_lt_one] with N H k; exact H.trans k

theorem Major.log_mul {a b : ℝ} {f : ℕ → ℝ} (hf : Major a f) (ab : a < b) :
    Major b (fun N => f N*log N) := by
  obtain ⟨C,c,H⟩ := hf
  have l := (isLittleO_log_rpow_atTop (sub_pos.mpr ab)).bound zero_lt_one
  refine ⟨C,c,?_⟩
  filter_upwards [H,tendsto_natCast_atTop_atTop.eventually l,eventually_ge_atTop 1] with N h s n
  have n1 : 1 ≤ (N:ℝ) := by exact_mod_cast n
  have np := zero_lt_one.trans_le n1
  simp only [Real.norm_eq_abs,abs_of_nonneg (log_nonneg n1),abs_of_nonneg (rpow_nonneg np.le _),one_mul] at s
  apply (mul_le_mul h s (log_nonneg n1) (mul_nonneg c.le (power_nonneg ..))).trans_eq
  rw [power,power,mul_assoc,←rpow_add np]; congr 2; ring

def ceiling (a : ℝ) (N : ℕ) := ⌈power a N⌉₊

theorem Major.ceiling {a : ℝ} (ha : 0 ≤ a) : Major a (fun N => (ceiling a N:ℝ)) := by
  apply ((Major.identity a).add (Major.const ha 1)).mono
  exact Eventually.of_forall fun N => (Nat.ceil_lt_add_one (power_nonneg a N)).le

theorem Major.capacity {γ : ℝ} (hγ : 0 ≤ γ) : Major γ (fun N => (RootDetector.capacity (power γ N):ℝ)) := by
  apply (((Major.identity γ).scale (show 0 ≤ (RootDetector.speedFloor/4)⁻¹ by norm_num [RootDetector.speedFloor])).add (Major.const hγ 1)).mono
  refine Eventually.of_forall fun N => ?_
  dsimp only [RootDetector.capacity]; push_cast
  gcongr
  simpa only [div_eq_inv_mul] using Nat.floor_le (div_nonneg (power_nonneg γ N) (by norm_num [RootDetector.speedFloor] : 0 ≤ RootDetector.speedFloor/4))

theorem Major.exp {a : ℝ} {f : ℕ → ℝ} (hf : Major a f) : Price a (fun N => exp (f N)) := by
  obtain ⟨C,c,H⟩ := hf; exact ⟨C,c,H.mono fun _ h => exp_le_exp.mpr h⟩

theorem Price.log {a : ℝ} {f : ℕ → ℝ} (hf : Price a f) (hp : ∀ᶠ N : ℕ in atTop, 0 < f N) : Major a (fun N => log (f N)) := by
  obtain ⟨C,c,H⟩ := hf; refine ⟨C,c,?_⟩
  filter_upwards [H,hp] with N h p; exact (log_le_iff_le_exp p).mpr h

theorem Price.of_major {a : ℝ} {f : ℕ → ℝ} (hf : Major a f) : Price a f := by
  obtain ⟨C,c,H⟩ := hf
  exact ⟨C,c,H.mono fun N h => h.trans (by linarith only [Real.add_one_le_exp (C*power a N)])⟩

theorem Price.raise {a b : ℝ} {f : ℕ → ℝ} (h : Price a f) (ab : a < b) : Price b f := by
  obtain ⟨C,c,H⟩ := h; refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [H,dominates ab C zero_lt_one] with N H k; exact H.trans (exp_le_exp.mpr k)

theorem Price.mul {a : ℝ} {f g : ℕ → ℝ} (hf : Price a f) (hg : Price a g)
    (g0 : ∀ᶠ N : ℕ in atTop, 0 ≤ g N) : Price a (fun N => f N*g N) := by
  obtain ⟨C,c,H⟩ := hf; obtain ⟨D,d,K⟩ := hg; refine ⟨C+D,by positivity,?_⟩
  filter_upwards [H,K,g0] with N h k g
  rw [add_mul,exp_add]; exact mul_le_mul h k g (exp_pos _).le

theorem Decay.of_exp {a : ℝ} {c : ℝ} (hc : 0 < c) : Decay a (fun N => exp (-c*power a N)) :=
  ⟨c,hc,Eventually.of_forall fun _ => le_rfl⟩

theorem Decay.mono {a : ℝ} {f g : ℕ → ℝ} (h : Decay a g) (le : ∀ᶠ N : ℕ in atTop, f N ≤ g N) : Decay a f := by
  obtain ⟨C,c,H⟩ := h; refine ⟨C,c,?_⟩; filter_upwards [H,le] with N H le; exact le.trans H

theorem Decay.lower {a b : ℝ} {f : ℕ → ℝ} (h : Decay b f) (ab : a < b) : Decay a f := by
  obtain ⟨c,cp,H⟩ := h; refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [H,dominates ab 1 cp] with N h k; exact h.trans (exp_le_exp.mpr (by linarith only [k]))

theorem Decay.price_mul {a b : ℝ} {f g : ℕ → ℝ} (h : Decay b g) (p : Price a f) (ab : a < b)
    (g0 : ∀ᶠ N : ℕ in atTop, 0 ≤ g N) : Decay b (fun N => f N*g N) := by
  obtain ⟨c,cp,H⟩ := h; obtain ⟨C,Cp,K⟩ := p
  refine ⟨c/2,half_pos cp,?_⟩
  filter_upwards [H,K,g0,dominates ab C (half_pos cp)] with N h k g0 dom
  apply (mul_le_mul k h g0 (exp_pos _).le).trans
  rw [←exp_add]; apply exp_le_exp.mpr; linarith only [dom]

theorem Decay.add {a : ℝ} (ha : 0 < a) {f g : ℕ → ℝ} (hf : Decay a f) (hg : Decay a g) :
    Decay a (fun N => f N+g N) := by
  obtain ⟨c,cp,H⟩ := hf; obtain ⟨d,dp,K⟩ := hg; let m := min c d
  have mp : 0 < m := lt_min cp dp
  refine ⟨m/2,half_pos mp,?_⟩
  filter_upwards [H,K,dominates ha (log 2) (half_pos mp)] with N h k dom
  have v := power_nonneg a N
  have e (x) (hx : m ≤ x) : exp (-x*power a N) ≤ exp (-m*power a N) := exp_le_exp.mpr (by gcongr)
  have sum := add_le_add (h.trans (e c (min_le_left ..))) (k.trans (e d (min_le_right ..)))
  apply sum.trans
  rw [←two_mul,show 2*exp (-m*power a N)=exp (log 2+(-m*power a N)) by rw [exp_add,exp_log (by norm_num : 0 < (2:ℝ))]]
  simp only [power,rpow_zero,mul_one] at dom
  apply exp_le_exp.mpr; dsimp [power]; linarith only [dom]

end PredictiveMemory.BPhysical.ReturnBudget.Asymptotic
