import PredictiveMemory.BPhysicalGevreyComp
import PredictiveMemory.BPhysicalGevreyStep

/-! Uniform derivative estimates for families of slices. The index may carry
the root translation and either fixed coordinate of the square. -/
noncomputable section
open Set Real
namespace PredictiveMemory.BPhysical.Gevrey

abbrev Smooth (f : ℝ → ℝ) := ContDiff ℝ (↑(⊤:ℕ∞) : WithTop ℕ∞) f

structure Family {ι : Type*} (σ : ℝ) (f : ι → ℝ → ℝ) : Prop where
  smooth : ∀ i, Smooth (f i)
  bounds : ∃ A ≥ (1:ℝ), ∃ B ≥ (1:ℝ), ∀ i n, ∀ x ∈ Icc (0:ℝ) 1,
    ‖iteratedDeriv n (f i) x‖ ≤ A*B^n*(n.factorial:ℝ)^σ

namespace Family
variable {ι : Type*} {σ : ℝ} {f g : ι → ℝ → ℝ}

theorem constant {a : ι → ℝ} (H : ℝ) (ha : ∀ i, |a i| ≤ H) :
    Family σ (fun i _ => a i) := by
  refine ⟨fun _ => contDiff_const, max 1 H,le_max_left ..,1,le_rfl,?_⟩
  intro i n x hx
  by_cases h : n=0
  · subst n; simpa using (ha i).trans (le_max_right 1 H)
  · simp only [iteratedDeriv_const,if_neg h,norm_zero]; positivity

theorem var (ι : Type*) : Family σ (fun (_ : ι) (x : ℝ) => x) := by
  refine ⟨fun _ => contDiff_id,1,le_rfl,1,le_rfl,?_⟩
  intro i n x hx
  rw [iteratedDeriv_fun_id]
  by_cases hn : n=0
  · subst n; simpa [abs_of_nonneg hx.1] using hx.2
  by_cases ho : n=1
  · subst n; simp
  · simp [hn,ho]; positivity

theorem add (hf : Family σ f) (hg : Family σ g) : Family σ (fun i x => f i x+g i x) := by
  obtain ⟨A,hA,B,hB,bf⟩ := hf.bounds
  obtain ⟨C,hC,D,hD,bg⟩ := hg.bounds
  refine ⟨fun i => (hf.smooth i).add (hg.smooth i),A+C,by linarith,max B D,hB.trans (le_max_left ..),?_⟩
  intro i n x hx
  rw [iteratedDeriv_fun_add ((hf.smooth i).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    ((hg.smooth i).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt]
  apply (norm_add_le ..).trans ((add_le_add (bf i n x hx) (bg i n x hx)).trans ?_)
  rw [add_mul,add_mul]
  apply add_le_add <;> gcongr <;> first | exact le_max_left .. | exact le_max_right ..

theorem mul (hσ : 0 ≤ σ) (hf : Family σ f) (hg : Family σ g) : Family σ (fun i x => f i x*g i x) := by
  obtain ⟨A,hA,B,hB,bf⟩ := hf.bounds
  obtain ⟨C,hC,D,hD,bg⟩ := hg.bounds
  refine ⟨fun i => (hf.smooth i).mul (hg.smooth i),A*C,one_le_mul_of_one_le_of_one_le hA hC,
    2*max B D,by linarith [le_max_left B D],?_⟩
  intro i n x hx
  exact mul_bound hσ (zero_le_one.trans hA) (zero_le_one.trans hB) (zero_le_one.trans hC) (zero_le_one.trans hD)
    x n ((hf.smooth i).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    ((hg.smooth i).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (fun j _ => bf i j x hx) (fun j _ => bg i j x hx)

theorem fixed (a : ℝ) : Family σ (fun (_ : ι) (_ : ℝ) => a) := constant |a| (fun _ => le_rfl)

theorem scale (hσ : 0 ≤ σ) (a : ℝ) (hf : Family σ f) : Family σ (fun i x => a*f i x) :=
  (fixed a).mul hσ hf

theorem shift (a : ℝ) (hf : Family σ f) : Family σ (fun i x => a+f i x) := (fixed a).add hf

theorem map (hσ : 1 ≤ σ) (hf : Family σ f) (g : ℝ → ℝ) (S : Set ℝ)
    (hS : ∀ i t, f i t ∈ S) (hg : ∀ n : ℕ, ∀ y ∈ S, ContDiffAt ℝ n g y)
    {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hb : ∀ n, ∀ y ∈ S, ‖iteratedDeriv n g y‖ ≤ A*B^n*(n.factorial:ℝ)^σ) :
    Family σ (fun i x => g (f i x)) := by
  obtain ⟨C,hC,D,hD,hi⟩ := hf.bounds
  refine ⟨?_,A,hA,B*C*D*2^σ,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB hC) hD) (one_le_rpow (by norm_num) (by linarith)),?_⟩
  · intro i
    apply contDiff_infty.mpr
    intro n; apply contDiff_iff_contDiffAt.mpr
    exact fun t => (hg n _ (hS i t)).comp t ((hf.smooth i).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  · intro i n x hx
    exact compose_bound hσ (zero_le_one.trans hA) hB hC (zero_le_one.trans hD) x n
      ((hf.smooth i).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (hg n _ (hS i x))
      (fun k _ => hb k _ (hS i x)) (fun k _ => hi i k x hx)

theorem order_one (p : ℕ) : 1 ≤ order p := by unfold order; linarith [show 0 ≤ ((2*p+1:ℕ):ℝ)⁻¹ by positivity]

theorem step_map (p : ℕ) (hf : Family (order p) f) : Family (order p) (fun i x => step p (f i x)) := by
  obtain ⟨A,hA,B,hB,h⟩ := step_bound p
  exact hf.map (order_one p) _ univ (by simp) (fun n _ _ => ((step_smooth p).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
    hA hB (fun n y _ => h n y)

theorem bump_map (p : ℕ) (hf : Family (order p) f) : Family (order p) (fun i x => bump p (f i x)) := by
  obtain ⟨C,hC,h⟩ := bump_bound p
  apply hf.map (order_one p) _ univ (by simp) (fun n _ _ => ((bump_smooth p).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
    (le_refl (1:ℝ)) (le_max_left 1 C)
  intro n y _
  rw [one_mul]
  exact (h n y).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC.le (le_max_right ..) _) (by positivity))

theorem invert (hσ : 1 ≤ σ) (hf : Family σ f) {a : ℝ} (ha : 0 < a) (hl : ∀ i t, a ≤ f i t) :
    Family σ (fun i t => (f i t)⁻¹) := by
  let M := max 1 a⁻¹
  have hp : 0 < M := zero_lt_one.trans_le (le_max_left ..)
  apply hf.map hσ (fun y => y⁻¹) (Ici a) hl (fun _ y hy => contDiffAt_id.inv (ha.trans_le hy).ne')
    (le_max_left 1 a⁻¹) (le_max_left 1 a⁻¹)
  intro n y hy
  have hY : 0 < y := ha.trans_le hy
  have hI : y⁻¹ ≤ M := (inv_anti₀ ha hy).trans (le_max_right ..)
  have hfac : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [iteratedDeriv_eq_iterate,show (fun t : ℝ => t⁻¹) = Inv.inv from rfl,iter_deriv_inv]
  rw [show (-1-(n:ℤ)) = -(↑(n+1):ℤ) by push_cast; ring,zpow_neg,zpow_natCast,← inv_pow]
  calc
    _ = (n.factorial:ℝ)*y⁻¹^(n+1) := by simp [norm_mul,abs_of_nonneg hY.le]
    _ ≤ (n.factorial:ℝ)^σ*M^(n+1) := mul_le_mul (by simpa using rpow_le_rpow_of_exponent_le hfac hσ)
      (pow_le_pow_left₀ (inv_pos.mpr hY).le hI _) (by positivity) (by positivity)
    _ = _ := by rw [pow_succ]; ring

theorem mix (P : ι → Prop) [DecidablePred P] (hf : Family σ f) (hg : Family σ g) :
    Family σ (fun i x => if P i then f i x else g i x) := by
  obtain ⟨A,hA,B,hB,bf⟩ := hf.bounds
  obtain ⟨C,hC,D,hD,bg⟩ := hg.bounds
  refine ⟨?_,max A C,hA.trans (le_max_left ..),max B D,hB.trans (le_max_left ..),?_⟩
  · intro i; by_cases h : P i <;> simp only [h,if_true,if_false] <;> first | exact hf.smooth i | exact hg.smooth i
  · intro i n x hx; by_cases h : P i
    · simp only [h,if_true]; apply (bf i n x hx).trans
      gcongr <;> exact le_max_left ..
    · simp only [h,if_false]; apply (bg i n x hx).trans
      gcongr <;> exact le_max_right ..

end Family
end PredictiveMemory.BPhysical.Gevrey
