import PredictiveMemory.LowerTime

noncomputable section
open Real Filter
namespace PredictiveMemory.LowerFamily

/-- A single scalar bound supplies the inverse-function radii and includes
the final division by N in the observable physical gain. -/
theorem inverse_radius_budget {E σ L η κ N : ℝ} (hE : 2≤E) (_hσ : 0<σ)
    (hη : 0<η) (hκ : 0<κ) (hN : 0<N) (hL : 0≤L)
    (hi : σ⁻¹ ≤ E^5) (hH : L ≤ E^2) (he : η⁻¹ ≤ E)
    (hK : κ⁻¹ ≤ E) (hpop : N ≤ E) :
    ∃ ρ R : ℝ, 0<ρ ∧ ρ≤1/8 ∧ 0<R ∧ R≤η/2 ∧
      σ⁻¹*R ≤ ρ/2 ∧ σ⁻¹*(L*ρ) ≤ 1/2 ∧ (E^18)⁻¹ ≤ R*κ/N := by
  have hE0 : 0<E := by linarith
  have hE1 : 1≤E := by linarith
  let ρ := (8*E^7)⁻¹
  let R := (16*E^12)⁻¹
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hR : 0<R := by dsimp [R]; positivity
  have hpow : ∀ i j : ℕ, i≤j → E^i ≤ E^j := fun i j hij => pow_le_pow_right₀ hE1 hij
  refine ⟨ρ,R,hρ,?_,hR,?_,?_,?_,?_⟩
  · rw [one_div]; dsimp [ρ]
    apply inv_anti₀ (by norm_num); linarith [one_le_pow₀ (n:=7) hE1]
  · have h : E⁻¹ ≤ η := (inv_le_comm₀ hE0 hη).2 he
    apply le_trans _ (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2))
    dsimp [R]; rw [div_eq_mul_inv,← mul_inv_rev]
    apply inv_anti₀ (by positivity)
    have h₁ : E ≤ E^12 := by simpa using hpow 1 12 (by decide)
    linarith
  · apply (mul_le_mul_of_nonneg_right hi hR.le).trans_eq
    dsimp [R,ρ]; field_simp; ring
  · apply (mul_le_mul hi (mul_le_mul_of_nonneg_right hH hρ.le) (mul_nonneg hL hρ.le) (by positivity)).trans
    dsimp [ρ]; field_simp; nlinarith only [show 0<E^7 by positivity]
  · have hk' : E⁻¹ ≤ κ := (inv_le_comm₀ hE0 hκ).2 hK
    apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk' hR.le) hN.le)
    apply le_trans _ (div_le_div_of_nonneg_left (mul_nonneg hR.le (inv_pos.mpr hE0).le) hN hpop)
    dsimp [R]; field_simp
    have h₄ : 16≤E^4 := by exact (by norm_num : (16:ℝ)=2^4).le.trans (pow_le_pow_left₀ (by norm_num) hE 4)
    exact h₄
/-- Instantiate the scalar budget for the local Hessian, the joint
Jacobian, the averaged writing columns and the uniform sign population. -/
theorem physical_radii (n : ℕ) {C c cℓ Cj Ch : ℝ}
    (hC : 0<C) (hc : 0<c) (hℓ : 0<cℓ) (hj : 0<Cj) (hh : 0<Ch) :
    ∃ B : ℝ, 0<B ∧ ∀ k : ℕ, 0<k →
      let d : ℝ := indexDim n k
      let M : ℝ := N n k+n
      let κ := exp (-(C*d^2*k))
      let η := exp (-(c*d))
      let ell := cℓ*κ/sqrt M
      let σ := ell*sqrt (κ^2/16)/(Cj*sqrt M)
      ∃ ρ R : ℝ, 0<ρ ∧ ρ≤1/8 ∧ 0<R ∧ R≤η/2 ∧
        σ⁻¹*R ≤ ρ/2 ∧ σ⁻¹*((Ch*sqrt M)*ρ) ≤ 1/2 ∧
        exp (-(B*d^2*k)) ≤ R*κ/(N n k:ℝ) := by
  let A := 10+C+c+cℓ⁻¹+4*Cj+Ch+(n:ℝ)
  have hA : 0<A := by dsimp [A]; positivity
  refine ⟨18*A,by positivity,?_⟩
  intro k hk
  let d : ℝ := indexDim n k
  let N' : ℝ := N n k
  let M := N'+(n:ℝ)
  let T := d^2*(k:ℝ)
  let E := exp (A*T)
  let κ := exp (-(C*T))
  let η := exp (-(c*d))
  let ell := cℓ*κ/sqrt M
  let σ := ell*sqrt (κ^2/16)/(Cj*sqrt M)
  have hN : N'=(2:ℝ)^(indexDim n k) := by dsimp [N']; exact_mod_cast sign_count (Index n k)
  have hd : 1 ≤ d := by dsimp [d]; exact_mod_cast index_pos n k hk
  have hk' : (1:ℝ)≤k := by exact_mod_cast hk
  have hN1 : 1≤N' := by rw [hN]; exact one_le_pow₀ (by norm_num)
  have hM1 : 1≤M := by dsimp [M]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hM : 0<M := zero_lt_one.trans_le hM1
  have hT : d≤T := by dsimp [T]; nlinarith [mul_le_mul_of_nonneg_left hk' (sq_nonneg d),mul_self_le_mul_self (by linarith : 0≤d-1) (by linarith : d-1≤d)]
  have hT1 : 1≤T := hd.trans hT
  have hE' : A≤E := by dsimp [E]; linarith [mul_le_mul_of_nonneg_left hT1 hA.le,add_one_le_exp (A*T)]
  have hE : 2≤E := by dsimp [A] at hE'; linarith [inv_pos.mpr hℓ,Nat.cast_nonneg (α:=ℝ) n]
  have hE0 : 0<E := exp_pos _
  have hnE : M≤E := by
    have h2 : (2:ℝ)^(indexDim n k) ≤ exp d := by
      dsimp [d]; rw [← mul_one (indexDim n k:ℝ)]
      rw [exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
    have hn : (n:ℝ)+1 ≤ exp ((n:ℝ)+1) := by linarith [add_one_le_exp ((n:ℝ)+1)]
    have hEd : 1≤exp d := one_le_exp (by linarith)
    calc M ≤ ((n:ℝ)+1)*exp d := by
           dsimp [M]; rw [hN]; nlinarith [mul_le_mul_of_nonneg_left hEd (Nat.cast_nonneg (α:=ℝ) n)]
         _ ≤ exp ((n:ℝ)+1+d) := by rw [exp_add]; exact mul_le_mul_of_nonneg_right hn (exp_pos _).le
         _ ≤ E := by
           apply exp_le_exp.mpr
           have ha' : (n:ℝ)+2 ≤ A := by dsimp [A]; linarith [inv_pos.mpr hℓ]
           nlinarith [mul_le_mul_of_nonneg_right ha' (show 0≤T by linarith),
             mul_le_mul_of_nonneg_left hT1 (Nat.cast_nonneg (α:=ℝ) n)]
  have hκ : 0<κ := exp_pos _
  have hη : 0<η := exp_pos _
  have hki : κ⁻¹ ≤ E := by
    dsimp [κ,E]; rw [← exp_neg,neg_neg]; apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (by linarith); dsimp [A]; linarith [inv_pos.mpr hℓ,Nat.cast_nonneg (α:=ℝ) n]
  have hei : η⁻¹ ≤ E := by
    dsimp [η,E]; rw [← exp_neg,neg_neg]; apply exp_le_exp.mpr
    apply mul_le_mul _ hT (by linarith) hA.le; dsimp [A]; linarith [inv_pos.mpr hℓ,Nat.cast_nonneg (α:=ℝ) n]
  have hσ : 0<σ := by dsimp [σ,ell]; positivity
  have hsig : σ⁻¹ ≤ E^5 := by
    have hsimp : σ⁻¹ = (4*Cj)*cℓ⁻¹*(κ⁻¹)^2*M := by
      dsimp [σ,ell]; rw [sqrt_div (sq_nonneg κ),sqrt_sq hκ.le]
      norm_num
      field_simp [ne_of_gt (sqrt_pos.mpr hM)]; nlinarith [sq_sqrt hM.le]
    rw [hsimp,show E^5=E*E*E^2*E by ring]
    have hcoef : 4*Cj ≤ E := by dsimp [A] at hE'; linarith [inv_pos.mpr hℓ,Nat.cast_nonneg (α:=ℝ) n]
    have hell : cℓ⁻¹ ≤ E := by dsimp [A] at hE'; linarith [Nat.cast_nonneg (α:=ℝ) n]
    exact mul_le_mul (mul_le_mul (mul_le_mul hcoef hell (by positivity) hE0.le)
      (pow_le_pow_left₀ (by positivity) hki 2) (sq_nonneg _) (by positivity)) hnE hM.le (by positivity)
  have hsqrt : sqrt M ≤ M := (sqrt_le_iff).2 ⟨hM.le,by nlinarith [mul_le_mul_of_nonneg_left hM1 hM.le]⟩
  have hC' : Ch ≤ E := by dsimp [A] at hE'; linarith [inv_pos.mpr hℓ,Nat.cast_nonneg (α:=ℝ) n]
  have hH : Ch*sqrt M ≤ E^2 := by rw [sq]; exact mul_le_mul hC' (hsqrt.trans hnE) (sqrt_nonneg _) hE0.le
  have hpop : N'≤E := (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) n)).trans hnE
  obtain ⟨ρ,R,hρ,hρ',hR,hR',hi,hs,hg⟩ := inverse_radius_budget hE hσ hη hκ
    (zero_lt_one.trans_le hN1) (mul_nonneg hh.le (sqrt_nonneg _)) hsig hH hei hki hpop
  have hge : exp (-(18*A*d^2*k)) = (E^18)⁻¹ := by
    dsimp [E,T]; rw [← exp_nat_mul,← exp_neg]; congr 1; push_cast; ring
  simpa only [mul_assoc] using
    (show ∃ ρ R : ℝ, 0<ρ ∧ ρ≤1/8 ∧ 0<R ∧ R≤η/2 ∧ σ⁻¹*R ≤ ρ/2 ∧
        σ⁻¹*((Ch*sqrt M)*ρ) ≤ 1/2 ∧ exp (-(18*A*d^2*k)) ≤ R*κ/N' from
      ⟨ρ,R,hρ,hρ',hR,hR',hi,hs,hge.le.trans hg⟩)
end PredictiveMemory.LowerFamily
