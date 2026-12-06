import PredictiveMemory.LowerMargins
import PredictiveMemory.LowerFamilyCharts

noncomputable section
open Real Filter
open scoped NNReal
namespace PredictiveMemory.LowerFamily
open LowerPulse PulseLift

theorem testBudget_pos {M : ℕ} (hM : 0<M) {level B : ℝ} (hl : 0<level) (hB : 0≤B) :
    0<testBudget M level B := by
  have hm : 1≤(M:ℝ) := by exact_mod_cast hM
  have hlog := log_nonneg (one_le_mul_of_one_le_of_one_le hm (by linarith [div_nonneg hB hl.le] : 1≤1+B/level))
  exact Nat.mul_pos hM (Nat.ceil_pos.mpr (by linarith))

/-- Parameters available to either physical short-test construction at
one fixed k. The stored radii satisfy the quantitative inversion bounds. -/
structure AccessScales (n k : ℕ) (η κ g signal : ℝ) where
  ell : ℝ≥0
  ell_pos : 0<ell
  ρ : ℝ
  R : ℝ
  hρ : 0<ρ
  hρ' : ρ≤1/8
  hR : 0<R
  fit : R≤η/2
  tiny : η≤1/8
  rows_near : ((n:ℝ)+1)*η<1
  variation : sqrt ((N n k:ℝ)+n)*((8*((n:ℝ)+1)*size n)*ell) ≤ κ/2
  total : let M := N n k+n
    let T := (testBudget M (κ^2/16) ((M:ℝ)*(2*((n:ℝ)+1))^2):ℝ)*(g+ell)
    T≤1/100 ∧ T<timeRadius n ∧ size n*T ≤ η/2
  read_time : g<timeRadius n ∧ η+g*size n < 1/4
  right_inverse : let M : ℝ := N n k+n
    let σ := (ell:ℝ)*sqrt (κ^2/16)/(2*((n:ℝ)+1)*sqrt M)
    σ⁻¹*R ≤ ρ/2 ∧ σ⁻¹*((32*sqrt M)*ρ) ≤ 1/2
  signal_le : signal ≤ R*κ/(N n k:ℝ)

theorem access_scales (n : ℕ) {c C D₀ K : ℝ} (hc : 0<c) (hC : 0<C)
    (hD : 0≤D₀) (hK : c+6≤K) : ∃ B : ℝ, 0<B ∧
    ∀ᶠ k : ℕ in atTop, let d : ℝ := indexDim n k
      Nonempty (AccessScales n k (exp (-(c*d))) (exp (-(C*d^2*k)))
        (D₀*d*k*exp (-(K*d))) (exp (-(B*d^2*k)))) := by
  let P := 8*((n:ℝ)+1)*size n
  let b := 2*((n:ℝ)+1)
  let V := size n+1
  let cℓ := 1/(2*(P+1))
  have hP : 0<P := by dsimp [P]; positivity [size_pos n]
  have hb : 0<b := by dsimp [b]; positivity
  have hV : 0<V := by dsimp [V]; positivity [size_pos n]
  have hℓ : 0<cℓ := by dsimp [cℓ]; positivity
  have hℓ1 : cℓ≤1 := by dsimp [cℓ]; apply (div_le_one (by positivity)).2; linarith
  have hℓ' : P*cℓ ≤ 1/2 := by dsimp [cℓ]; field_simp; linarith
  obtain ⟨B,hB,hscale⟩ := physical_radii n hC hc hℓ hb (show (0:ℝ)<32 by norm_num)
  let τ := min (1/100:ℝ) (timeRadius n)
  have ht : 0<τ := lt_min (by norm_num) (by unfold timeRadius; positivity [size_pos n])
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),time_neighborhood n hc ht,
    total_physical_time n hc hK hC hℓ hℓ1 hD (sq_nonneg b) hV] with k hk hη htime
  let d : ℝ := indexDim n k
  let M := N n k+n
  let κ := exp (-(C*d^2*k))
  let η := exp (-(c*d))
  let g := D₀*d*k*exp (-(K*d))
  let ell := cℓ*κ/sqrt (M:ℝ)
  let J := testBudget M (κ^2/16) ((M:ℝ)*b^2)
  let T := (J:ℝ)*(g+ell)
  have hM : 0<M := Nat.add_pos_left Fintype.card_pos _
  have hMr : 0<(M:ℝ) := by exact_mod_cast hM
  have hκ : 0<κ := exp_pos _
  have hη0 : 0<η := exp_pos _
  have hell : 0<ell := by dsimp [ell]; positivity
  let ℓ : ℝ≥0 := ⟨ell,hell.le⟩
  have hg : 0≤g := by dsimp [g,d]; positivity
  have hJ : 1≤(J:ℝ) := by exact_mod_cast testBudget_pos hM (by positivity : 0<κ^2/16) (mul_nonneg hMr.le (sq_nonneg b))
  have hT : g+ell ≤ T := le_mul_of_one_le_left (add_nonneg hg hell.le) hJ
  have hT0 : 0≤T := (add_nonneg hg hell.le).trans hT
  have hsize : V*T ≤ η/2 := by
    have hh := htime.2
    change V*((testBudget M (κ^2/16) (b^2*(M:ℝ)):ℝ)*(g+ell)) ≤ η/2 at hh
    rw [mul_comm (b^2) (M:ℝ)] at hh
    exact hh
  have hVs : size n*T ≤ η/2 := le_trans (mul_le_mul_of_nonneg_right (by dsimp [V]; linarith : size n≤V) hT0) hsize
  have hTsm : T<η := by
    have hV1 : 1≤V := by dsimp [V]; linarith [size_pos n]
    linarith [mul_le_mul_of_nonneg_right hV1 hT0]
  have hηt : η<τ := hη.2.2
  have h100 : η<1/100 := hηt.trans_le (min_le_left ..)
  have hrad : η<timeRadius n := hηt.trans_le (min_le_right ..)
  have hgT : g≤T := (le_add_of_nonneg_right hell.le).trans hT
  obtain ⟨ρ,R,hρ,hρ',hR,hfit,hi,hH,hgain⟩ := hscale k hk
  refine ⟨⟨ℓ,hell,ρ,R,hρ,hρ',hR,hfit,by change η≤1/8; linarith,hη.2.1,?_,
    ⟨(hTsm.trans h100).le,hTsm.trans hrad,hVs⟩,
    ⟨hgT.trans_lt (hTsm.trans hrad),?_⟩,?_,hgain⟩⟩
  · change sqrt ((N n k:ℝ)+n)*(P*ell) ≤ κ/2
    have eq' : sqrt ((N n k:ℝ)+n)*(P*ell) = (P*cℓ)*κ := by
      dsimp [ell,M]; push_cast; field_simp
    rw [eq']; linarith [mul_le_mul_of_nonneg_right hℓ' hκ.le]
  · change η+g*size n<1/4
    nlinarith [mul_le_mul_of_nonneg_right hgT (size_pos n).le]
  · dsimp only [ℓ,ell,M,b,κ,d]
    push_cast
    exact ⟨hi,hH⟩
end PredictiveMemory.LowerFamily
