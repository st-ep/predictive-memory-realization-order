import PredictiveMemory.LowerFamilyObservables
import PredictiveMemory.LowerFamilyNeighborhood
import PredictiveMemory.LowerNeighborhood
import PredictiveMemory.LowerWriteOracle

/-! Uniform values of the read and transported write tests at nearby initial states. -/
noncomputable section
open Set Metric Finset MvPolynomial Real Filter
open scoped Topology
namespace PredictiveMemory.LowerFamily.PulseLift

theorem eval_origin {n : ℕ} (p : Poly n) :
    aeval (0 : Coord ℂ n) p = (eval (0 : State (n+1)) p : ℝ) := by simp

theorem writing_drift {n : ℕ} (i : Fin (n+1)) (V : Field n) (x y : Coord ℂ n) {L η : ℝ}
    (hη : 0≤η) (hη1 : η≤1) (hy : ‖y‖≤η) (hL : 1≤L)
    (ho : ‖evalField V (0 : Coord ℂ n)‖ ≤ 1)
    (hd : ‖evalField V x-evalField V (0 : Coord ℂ n)‖ ≤ L*η) :
    ‖aeval (embed x y) (writeObs (basisRow i) V) - evalField V (0 : Coord ℂ n) i‖ ≤
      (2*(n+1:ℝ)+1)*(L*η) := by
  have hV : ‖evalField V x‖≤1+L*η := (norm_le_norm_sub_add _ _).trans (by linarith)
  have hw : aeval (embed x y) (writeObs (basisRow i) V) =
      evalField V x i + ∑ j, y j * evalField V x j := by
    rw [write_embed]; simp [basisRow,Pi.single_apply,apply_ite Complex.ofReal,add_mul,ite_mul,Finset.sum_add_distrib,evalField]
  rw [hw,add_sub_right_comm]; apply (norm_add_le _ _).trans
  have h₁ : ‖evalField V x i-evalField V (0 : Coord ℂ n) i‖ ≤ L*η :=
    (norm_le_pi_norm (evalField V x-evalField V (0 : Coord ℂ n)) i).trans hd
  have h₂ : ‖∑ j, y j*evalField V x j‖ ≤ (n+1:ℝ)*(η*(1+L*η)) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : Fin (n+1), η*(1+L*η) := sum_le_sum fun j _ => by rw [norm_mul]; exact mul_le_mul ((norm_le_pi_norm _ _).trans hy) ((norm_le_pi_norm _ _).trans hV) (norm_nonneg _) hη
      _ = _ := by simp
  have h₃ : η*(1+L*η) ≤ 2*(L*η) := by nlinarith only [mul_le_mul_of_nonneg_right hL hη,mul_le_mul_of_nonneg_right hη1 (mul_nonneg (zero_le_one.trans hL) hη)]
  nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (by positivity : 0≤(n+1:ℝ))]

theorem translation_modulus (n : ℕ) : ∃ G : ℝ, 1≤G ∧ ∀ k, 0<k → ∀ (ξ : Units n k) (j : Fin (n+1)) (x : Coord ℂ n),
    ‖x‖ < 1/2 → ‖evalField (translation ξ j) x-evalField (translation ξ j) (0:Coord ℂ n)‖ ≤ G*‖x‖ := by
  let bound (j : Fin (n+1)) := (LieExpr.translate j).cost * (4*(LieExpr.translate j).length:ℝ)^(2*(LieExpr.translate j).length-1)
  let B := 1+∑ j, bound j
  have hpos (j : Fin (n+1)) : 0≤bound j := mul_nonneg (LieExpr.cost_nonneg _) (by positivity)
  have hB : 1≤B := by dsimp [B]; linarith [sum_nonneg (s:=Finset.univ) (fun i _ => hpos i)]
  refine ⟨4*B,by linarith,?_⟩; intro k hk ξ j x hx
  have hu (w : Coord ℂ n) (hw : w∈ball 0 1) : ‖evalField (translation ξ j) w‖ ≤ B := by
    rw [← LieExpr.translate_field]
    exact (LieExpr.field_bound_unit hk ξ _ w (le_of_lt (mem_ball_zero_iff.mp hw))).trans
      (by change bound j ≤ B; have := single_le_sum (f:=bound) (fun i _ => hpos i) (mem_univ j); dsimp [B]; linarith)
  simpa using norm_diff_origin (r:=1) zero_lt_one (fun z => (hasFDeriv_field _ z).differentiableAt) hu hx

/-- Walsh reads, Walsh writes and the complete list of elementary translation
writes share one exponential neighborhood chosen before the polynomial degree. -/
theorem local_tests (n : ℕ) {ζ : ℝ} (hζ : 0<ζ) :
    ∃ c : ℝ, 0<c ∧ ∀ k, 4≤k → let d := indexDim n k
      let η := exp (-(c*d))
      ∀ (ξ : Units n k) (S : Finset (Index n k)) (x y : Coord ℂ n), ‖x‖≤η → ‖y‖≤η →
      ‖aeval (embed x 0) (readObs (readProducts ξ S.toList)) - (character S ξ : ℂ)‖ * sqrt (N n k) ≤ ζ ∧
      (∀ i : Fin (n+1), S.Nonempty →
        ‖aeval (embed x y) (writeObs (basisRow i) (writeProducts ξ S.toList)) -
          (if i=0 then (((-1:ℝ)^S.card*(1/8)*character S ξ):ℂ) else 0)‖ * sqrt (N n k) ≤ ζ) ∧
      ∀ i j : Fin (n+1), ‖aeval (embed x y) (writeObs (basisRow i) (translation ξ j)) -
        (if i=j then 1 else 0)‖ * sqrt (N n k) ≤ ζ := by
  obtain ⟨C,_,H⟩ := product_neighborhood n
  obtain ⟨G,hG,htr⟩ := translation_modulus n
  let F := (2*(n+1:ℝ)+1)*G
  have hF : 1≤F := one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hG
  have hF0 : 0<F := zero_lt_one.trans_le hF
  obtain ⟨c,hc,Hc⟩ := neighborhood_scale n C (div_pos hζ hF0)
  refine ⟨c,hc,?_⟩; intro k hk; dsimp only
  let d := indexDim n k; let η := exp (-(c*d)); let r := (((k:ℝ)+1)^C*2^d)⁻¹
  let L := 4*16^d/r
  have hη : 0<η := exp_pos _
  have hr : 0<r := by dsimp [r]; positivity
  have hr1 : r≤1 := inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) (one_le_pow₀ (by norm_num)))
  have hL : 1≤L := (le_div_iff₀ hr).mpr (by linarith [one_le_pow₀ (n:=d) (by norm_num : (1:ℝ)≤16)])
  obtain ⟨hsmall,hbud⟩ := Hc k (by omega)
  change η≤r/4 at hsmall
  change (L+16^d)*η*sqrt (N n k)≤ζ/F at hbud
  have hfin : F*(L*η)*sqrt (N n k) ≤ ζ := by
    have hb := (le_div_iff₀ hF0).mp hbud
    have hh := mul_nonneg (mul_nonneg (by positivity : 0≤(16:ℝ)^d) hη.le) (sqrt_nonneg (N n k))
    nlinarith only [hb,mul_nonneg hh hF0.le]
  intro ξ S x y hx hy
  have Hx : ‖x‖<r/2 := by linarith
  obtain ⟨hread,hwrite⟩ := H k hk ξ S x Hx
  have hr0 : aeval (0 : Coord ℂ n) (readProducts ξ S.toList) = (character S ξ:ℂ) := by rw [eval_origin,read_character (by omega)]
  have hread' : ‖aeval (embed x 0) (readObs (readProducts ξ S.toList))-(character S ξ:ℂ)‖ ≤ L*η := by
    rw [read_embed]; simp only [Pi.zero_apply,add_zero,one_mul,←hr0]; exact hread.trans (mul_le_mul_of_nonneg_left hx (zero_le_one.trans hL))
  have final {v : ℝ} (hv : v≤F*(L*η)) : v*sqrt (N n k) ≤ ζ := (mul_le_mul_of_nonneg_right hv (sqrt_nonneg _)).trans hfin
  refine ⟨final (hread'.trans (le_mul_of_one_le_left (by positivity) hF)),?_,?_⟩
  · intro i hS
    have hh (a : Fin (n+1)) : evalField (writeProducts ξ S.toList) (0 : Coord ℂ n) a =
        if a=0 then (((-1:ℝ)^S.card*(1/8)*character S ξ):ℂ) else 0 := by
      rw [evalField,eval_origin,write_character (by omega) ξ S hS]; split_ifs <;> simp
    have ho : ‖evalField (writeProducts ξ S.toList) (0 : Coord ℂ n)‖≤1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr; intro a; rw [hh]; split_ifs <;>
        norm_num [character,abs_sign]
    rw [←hh]; apply final
    exact (writing_drift i _ x y hη.le (by linarith) hy hL ho (hwrite.trans (mul_le_mul_of_nonneg_left hx (zero_le_one.trans hL)))).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hG) (by positivity))
  · intro i j
    have hh (a : Fin (n+1)) : evalField (translation ξ j) (0 : Coord ℂ n) a = if a=j then 1 else 0 := by
      rw [evalField,eval_origin,translation_zero (by omega)]; split_ifs <;> simp
    have ho : ‖evalField (translation ξ j) (0 : Coord ℂ n)‖≤1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr; intro a; rw [hh]; split_ifs <;> norm_num
    have hd := (htr k (by omega) ξ j x (by linarith)).trans (mul_le_mul_of_nonneg_left hx (zero_le_one.trans hG))
    rw [←hh]; apply final
    apply (writing_drift i _ x y hη.le (by linarith) hy hG ho hd).trans
    dsimp [F]; nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hη.le hL) (zero_le_one.trans hG)) (by positivity : 0≤2*(n+1:ℝ)+1)]

end PredictiveMemory.LowerFamily.PulseLift
