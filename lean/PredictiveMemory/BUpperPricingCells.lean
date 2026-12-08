import PredictiveMemory.BUpperPricing
import PredictiveMemory.BUpperCellRows
import PredictiveMemory.BUpperGroupProjection

noncomputable section
open Real Filter Finset
namespace PredictiveMemory.Cubic

/-- One charge per true cell, including the signed row's share of one
group projection. The last three tolerances pay for two signed decodes
and a further uniform implementation error at this cell. -/
def windowCellCharge (n q : ℕ) (h δ W σ κ : ℝ) :=
  (∑ j ∈ range q,(3:ℝ)^j*((δ+20*W)*σ))+
  3^q*(h^q*((δ+W*(12*δ))+(δ+W*(12*δ+(2*δ+σ)))+W*(2*δ))+W*σ)+
  3^q*(h^q*(W*(6400*sqrt n)*h*κ))+
  12*δ*(3^q*((h^q+h^q)*W))+3*σ

theorem cell_charge_mono {n q : ℕ} {h t δ W σ κ E D : ℝ} (ht : 0 ≤ t) (th : t ≤ h)
    (hd : 0 ≤ δ) (sw : 0 ≤ W) (ss : 0 ≤ σ) (sk : 0 ≤ κ) (e : E ≤ 12*δ) (d : D ≤ 2*δ+σ) :
    (∑ j ∈ range q,(3:ℝ)^j*((δ+20*W)*σ))+
    3^q*(t^q*((δ+W*E)+(δ+W*(E+D))+W*(2*δ))+W*σ)+
    3^q*(t^q*(W*(6400*sqrt n)*t*κ))+
    12*δ*(3^q*((t^q+t^q)*W))+3*σ ≤ windowCellCharge n q h δ W σ κ := by
  have hh := ht.trans th
  have step := pow_le_pow_left₀ ht th q
  have innerCharge := add_le_add (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left e sw) δ)
    (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add e d) sw) δ)) (le_refl (W*(2*δ)))
  have innerBound := mul_le_mul_of_nonneg_left innerCharge (pow_nonneg ht q)
  have rise := mul_le_mul_of_nonneg_right step (show 0 ≤ δ+W*(12*δ)+(δ+W*(12*δ+(2*δ+σ)))+W*(2*δ) by positivity)
  have tr := innerBound.trans rise
  unfold windowCellCharge
  gcongr

theorem choose_cell_accuracy (n q : ℕ) {M h δ W : ℝ} (mp : 0 < M) (hp : 0 ≤ h)
    (dp : 0 < δ) (wp : 1 ≤ W) (total : M*(3*h)^q*W ≤ 1/1000000) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ M*windowCellCharge n q h δ W σ σ ≤ δ/8 := by
  let X := (∑ j ∈ range q,(3:ℝ)^j*(δ+20*W))+3^q*(h^q*W+W)+
    3^q*(h^q*(W*(6400*sqrt n)*h))+3
  have X0 : 0 ≤ X := by dsimp [X]; positivity [zero_le_one.trans wp, sum_nonneg (s:=range q) (fun j _ => by positivity : ∀ j ∈ range q, 0 ≤ (3:ℝ)^j*(δ+20*W))]
  let σ := min 1 (δ/(16*(1+M*X)))
  have den : 0 < 16*(1+M*X) := by positivity
  have sp : 0 < σ := lt_min (by norm_num) (div_pos dp den)
  have allowance := (le_div_iff₀ den).mp (min_le_right (1:ℝ) (δ/(16*(1+M*X))))
  change σ*(16*(1+M*X)) ≤ δ at allowance
  have mul := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right dp.le wp) (pow_nonneg hp q)
  have wt := mul_le_mul_of_nonneg_left mul (by positivity : 0 ≤ (3:ℝ)^q)
  have priced := mul_le_mul_of_nonneg_right total dp.le
  have id : windowCellCharge n q h δ W σ σ =
      3^q*h^q*(2*δ+52*(W*δ))+X*σ := by
    unfold windowCellCharge X
    simp only [add_mul,←mul_assoc,Finset.sum_mul]; ring
  refine ⟨σ,sp,min_le_left ..,?_⟩
  rw [id]
  rw [mul_pow] at priced
  have paid := mul_le_mul_of_nonneg_left wt mp.le
  have capX : M*X*σ ≤ δ/16 := by linarith only [allowance,sp]
  calc
    _ ≤ 54*(M*((3:ℝ)^q*h^q)*W*δ) + M*X*σ := by linarith only [paid]
    _ ≤ 54*((1/1000000)*δ) + δ/16 := add_le_add (mul_le_mul_of_nonneg_left priced (by norm_num)) capX
    _ ≤ _ := by linarith only [dp]

end PredictiveMemory.Cubic
