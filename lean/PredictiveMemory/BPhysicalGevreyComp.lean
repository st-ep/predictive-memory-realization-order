import PredictiveMemory.BPhysicalGevrey
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.MeanInequalitiesPow

/-! Quantitative Gevrey composition. Evaluating the ordinary chain rule on
two reciprocal functions controls the whole weighted set of partitions. -/
noncomputable section
open Set Filter Real Finset
open scoped Topology
namespace PredictiveMemory.BPhysical.Gevrey

private def reciprocal (a x : ℝ) := (1-a*x)⁻¹
private theorem inv_jet (a : ℝ) (n : ℕ) :
    iteratedDeriv n (reciprocal a) 0 = n.factorial*a^n := by
  have he : reciprocal a = fun x : ℝ => ((-a)*x+1)⁻¹ := by funext x; dsimp [reciprocal]; ring
  rw [he,iteratedDeriv_eq_iterate,iter_deriv_inv_linear]
  simp only [mul_zero,zero_add,one_zpow,mul_one]
  rw [show -a=(-1)*a by ring,mul_pow]
  have h : (-1:ℝ)^n*(-1)^n=1 := by rw [←mul_pow]; norm_num
  linear_combination ((n.factorial:ℝ)*a^n)*h

def partitionWeight {n : ℕ} (part : OrderedFinpartition n) : ℝ :=
  (part.length.factorial:ℝ) * ∏ j, ((part.partSize j).factorial:ℝ)

theorem partition_sum (n : ℕ) : ∑ part : OrderedFinpartition n, partitionWeight part ≤ n.factorial*(2:ℝ)^n := by
  let F := reciprocal 1
  let G := fun x => F x - 1
  have hrec (a : ℝ) (k : ℕ) : ContDiffAt ℝ k (reciprocal a) 0 := by unfold reciprocal; fun_prop (disch := norm_num)
  have hF : ContDiffAt ℝ n F 0 := hrec _ _
  have hG : ContDiffAt ℝ n G 0 := hF.sub contDiffAt_const
  have h0 : G 0 = 0 := by norm_num [G,F,reciprocal]
  have hjet (j : ℕ) (hj : 0 < j) : iteratedDeriv j G 0 = j.factorial := by
    change iteratedDeriv j (fun t => F t-1) 0 = _
    rw [iteratedDeriv_fun_sub (hrec 1 j) contDiffAt_const]
    simp [iteratedDeriv_const,hj.ne',inv_jet]
  have he := iteratedDeriv_comp_eq_sum_orderedFinpartition (f:=G) (g:=F)
    (x:=0) (i:=n) (by simpa only [h0] using hF) hG le_rfl
  have compEq : iteratedDeriv n (F ∘ G) 0 = ∑ part : OrderedFinpartition n, partitionWeight part := by
    rw [he]
    apply sum_congr rfl; intro part _
    simp only [h0,F,inv_jet,one_pow,mul_one,partitionWeight]
    congr 1; apply prod_congr rfl; intro i _; exact hjet _ (part.partSize_pos i)
  rw [← compEq]
  by_cases hn : n=0
  · subst n; norm_num [F,G,reciprocal]
  let H := fun t : ℝ => (reciprocal 2 t + 1)*(1/2)
  have eq : F ∘ G =ᶠ[𝓝 (0:ℝ)] H := by
    filter_upwards [eventually_lt_nhds (show (0:ℝ)<1/4 by norm_num)] with x hx
    dsimp [F,G,H,reciprocal]
    have h : 1-1*x ≠ 0 := by linarith
    have h' : 1-2*x ≠ 0 := by linarith
    simp only [one_mul] at h ⊢
    have den : 1-((1-x)⁻¹-1)=(1-2*x)/(1-x) := by field_simp [h]; ring
    rw [den,inv_div]
    rw [inv_eq_one_div]
    have hh := mul_inv_cancel₀ (a:=1-x*2) (by linarith : 1-x*2≠0)
    field_simp [h']; ring_nf at hh ⊢; linarith
  rw [eq.iteratedDeriv_eq n]
  change iteratedDeriv n (fun t => (reciprocal 2 t+1)*(1/2)) 0 ≤ _
  rw [iteratedDeriv_mul_const_field]
  have add : iteratedDeriv n (fun t => reciprocal 2 t+1) 0 = iteratedDeriv n (reciprocal 2) 0 := by
    rw [iteratedDeriv_fun_add (hrec 2 n) contDiffAt_const]
    simp [iteratedDeriv_const,hn]
  rw [add,inv_jet]
  nlinarith [show 0 ≤ ((n.factorial:ℝ)*2^n) by positivity]

private theorem sum_power {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) {σ : ℝ} (hσ : 1 ≤ σ) :
    (∑ i ∈ s, (f i)^σ) ≤ (∑ i ∈ s, f i)^σ := by
  classical
  induction s using Finset.induction with
  | empty => simp [Real.zero_rpow (by linarith : σ≠0)]
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (add_le_add le_rfl ih).trans (Real.add_rpow_le_rpow_add (hf i) (sum_nonneg fun i _ => hf i) hσ)

/-- A pointwise chain-rule estimate, with bounds uniform in the evaluation
point whenever the supplied envelopes are uniform there. -/
theorem compose_bound {σ A B C D : ℝ} (hσ : 1 ≤ σ) (hA : 0 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) (hD : 0 ≤ D)
    {f g : ℝ → ℝ} (x : ℝ) (n : ℕ) (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x))
    (houter : ∀ k ≤ n, ‖iteratedDeriv k g (f x)‖ ≤ A*B^k*(k.factorial:ℝ)^σ)
    (hinner : ∀ k ≤ n, ‖iteratedDeriv k f x‖ ≤ C*D^k*(k.factorial:ℝ)^σ) :
    ‖iteratedDeriv n (g ∘ f) x‖ ≤ A*(B*C*D*2^σ)^n*(n.factorial:ℝ)^σ := by
  have hweight (part : OrderedFinpartition n) : 0 ≤ partitionWeight part := by unfold partitionWeight; positivity
  have hBC : 1 ≤ B*C := one_le_mul_of_one_le_of_one_le hB hC
  have hterm (part : OrderedFinpartition n) :
      ‖iteratedDeriv part.length g (f x)*∏ j, iteratedDeriv (part.partSize j) f x‖ ≤
      A*(B*C*D)^n*(partitionWeight part)^σ := by
    rw [norm_mul,norm_prod]
    apply (mul_le_mul (houter part.length part.length_le)
      (prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hinner _ (part.partSize_le i)))
      (prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)).trans
    have hsum : ∑ j, part.partSize j = n := by simpa using Fintype.card_congr part.equivSigma
    have hr : (∏ j, ((part.partSize j).factorial:ℝ))^σ = ∏ j, ((part.partSize j).factorial:ℝ)^σ :=
      (Real.finset_prod_rpow _ _ (by intros; positivity) _).symm
    rw [partitionWeight,mul_rpow (by positivity) (by positivity),hr,Finset.prod_mul_distrib,
      Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.prod_pow_eq_pow_sum,hsum,mul_pow (B*C) D]
    have hs := pow_le_pow_right₀ hBC part.length_le
    rw [mul_pow] at hs
    calc
      _ = A*((B^part.length*C^part.length)*D^n)*((part.length.factorial:ℝ)^σ*∏ j, ((part.partSize j).factorial:ℝ)^σ) := by ring
      _ ≤ _ := by gcongr
  rw [iteratedDeriv_comp_eq_sum_orderedFinpartition hg hf le_rfl]
  apply (norm_sum_le ..).trans ((sum_le_sum (fun part _ => hterm part)).trans ?_)
  rw [← Finset.mul_sum]
  have hsum := (sum_power univ partitionWeight hweight hσ).trans
    (Real.rpow_le_rpow (sum_nonneg (fun part _ => hweight part)) (partition_sum n) (by linarith))
  apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ A*(B*C*D)^n)).trans_eq
  rw [mul_rpow (by positivity) (by positivity),← Real.rpow_pow_comm (by norm_num : 0 ≤ (2:ℝ)) σ n,mul_pow]
  ring

end PredictiveMemory.BPhysical.Gevrey
