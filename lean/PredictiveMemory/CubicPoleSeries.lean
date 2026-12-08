import PredictiveMemory.CubicDesignAtScale
import PredictiveMemory.CubicExponents

noncomputable section
open Real Filter Set Finset
namespace PredictiveMemory.CubicExperiment.Packing

structure PoleSeries where
  Atom : Type
  [finite : Fintype Atom]
  weight : Atom → ℝ
  rate : Atom → ℝ
  range : ∀ i, rate i ∈ Set.Icc 1 2
attribute [instance] PoleSeries.finite

def PoleSeries.value (P : PoleSeries) (z : ℝ) := ∑ i,P.weight i*exp (-P.rate i*z)
def PoleSeries.mass (P : PoleSeries) := ∑ i,|P.weight i|

def PoleSeries.ofList (p : List (ℕ × ℝ)) (rate : ℕ → ℝ)
    (h : ∀ a ∈ p, rate a.1 ∈ Set.Icc 1 2) : PoleSeries :=
  ⟨Fin p.length,fun i => (p.get i).2,fun i => rate (p.get i).1,fun i => h _ (List.get_mem ..)⟩

theorem list_sum {α : Type*} (p : List α) (f : α → ℝ) :
    ∑ i : Fin p.length,f (p.get i)=(p.map f).sum := by
  induction p with
  | nil => simp
  | cons a p ih => simp [Fin.sum_univ_succ,ih]

structure KernelSeries {k S : ℕ} (D : ScoreDesign k S) where
  span : PoleSeries
  delay : PoleSeries
  smoothing : PoleSeries
  span_eq : ∀ z, D.span z=span.value z
  delay_eq : ∀ z, D.delay z=delay.value z
  smoothing_eq : ∀ z,D.smoothing z=smoothing.value z

theorem design_poles {a : ℝ} (s : Scales a) (lo root c accuracy : ℝ) {R : ℕ} (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ (hn : 1 < (N:ℝ)) (hs : 0 < count root (margin N) (width s N) s.k),
      let D := designAt s lo root c accuracy R N hn hs
      ∃ P : KernelSeries D, P.span.mass^2*P.delay.mass*P.smoothing.mass ≤ exp (C*N*log N) := by
  obtain ⟨K,kp,degree⟩ := degree_cost accuracy hR
  let C := 138*log 15+K*log 9
  refine ⟨C,by dsimp [C]; positivity [log_pos (by norm_num : (1:ℝ)<15), log_pos (by norm_num : (1:ℝ)<9)],?_⟩
  have lg := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  filter_upwards [degree,rate_eventually hR,eventually_ge_atTop 2,lg] with N cost rate n₂ hlog hn hs
  intro D
  have np : 0 < N := by omega
  let a := bankRate R N
  let m := smoothingDegree accuracy R N
  obtain ⟨mp,_⟩ := smoothing_degree_lower accuracy rate.1 rate.2.1
  let h := (N:ℝ)^(s.γ-1)
  have hp : 0 < h := rpow_pos_of_pos (zero_lt_one.trans hn) _
  have h1 : h ≤ 1 := rpow_le_one_of_one_le_of_nonpos hn.le (by linarith only [s.span.2.2.1,s.span.2.2.2.2.2])
  obtain ⟨p,pm,pb,pe⟩ := span_poles np hp.le h1
  obtain ⟨d,dm,db,de⟩ := delay_poles np
  let S := PoleSeries.ofList p (fun i => 1+(i:ℝ)/N) pm
  let T := PoleSeries.ofList d (fun i => 1+(i:ℝ)/(256*N)) dm
  let L : PoleSeries := ⟨↥(poles m),fun i => smoothingCoeff m i.val,fun i => smoothingRate a m i.val,
    fun i => smoothingRate_mem ⟨rate.1.le,rate.2.1⟩ mp i.property⟩
  have ps : S.mass ≤ 15^N := (list_sum p (fun a => |a.2|)).le.trans pb
  have pd : T.mass ≤ 15^(136*N) := (list_sum d (fun a => |a.2|)).le.trans db
  have pl : L.mass ≤ 9^m := by
    change (∑ i : ↥(poles m), |smoothingCoeff m i.val|) ≤ 9^m
    rw [sum_coe_sort (poles m) (fun i => |smoothingCoeff m i|)]
    exact smoothingCoeff_mass m
  refine ⟨⟨S,T,L,fun z => (pe z).trans (list_sum p (fun i => i.2*exp (-(1+(i.1:ℝ)/N)*z))).symm,
    fun z => (de z).trans (list_sum d (fun i => i.2*exp (-(1+(i.1:ℝ)/(256*N))*z))).symm,
    fun z => ?_⟩,?_⟩
  · change smoothing a m z=∑ i : ↥(poles m),smoothingCoeff m i.val*exp (-smoothingRate a m i.val*z)
    rw [sum_coe_sort (poles m) (fun i => smoothingCoeff m i*exp (-smoothingRate a m i*z))]
    exact smoothing_eq_poles a m z
  · have mass0 (x : PoleSeries) : 0 ≤ x.mass := sum_nonneg fun _ _ => abs_nonneg _
    change S.mass^2*T.mass*L.mass ≤ _
    apply (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (mass0 S) ps 2) pd (mass0 T) (by positivity)) pl (mass0 L) (by positivity)).trans
    have eq15 (p : ℕ) : (15:ℝ)^p = exp ((p:ℝ)*log 15) := by rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<15)]
    have eq9 : (9:ℝ)^m = exp ((m:ℝ)*log 9) := by rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<9)]
    rw [eq15 N,eq15 (136*N), eq9,← exp_nat_mul,← exp_add,← exp_add]
    apply exp_le_exp.mpr
    have c := mul_le_mul_of_nonneg_right cost (log_nonneg (by norm_num : (1:ℝ) ≤ 9))
    have n := mul_le_mul_of_nonneg_left hlog (mul_nonneg (Nat.cast_nonneg N) (log_nonneg (by norm_num : (1:ℝ) ≤15)))
    change 1 ≤ log (N:ℝ) at hlog
    change (N:ℝ)*log 15*1 ≤ (N:ℝ)*log 15*log N at n
    dsimp only [m,C] at *; push_cast; nlinarith only [c,n]

end PredictiveMemory.CubicExperiment.Packing
