import PredictiveMemory.BUpperWordSamples

/-! Finite signed programs and their uniform one-letter accuracy, for both
normalized vector fields. -/
noncomputable section
open Set Filter Metric Finset
open scoped Topology NNReal
namespace PredictiveMemory.Cubic

theorem pulse_bank_budget {r c : ℝ} (hr : 0 < r) (hr' : r ≤ 1/16) (hc : 0 < c) (hsize : c*480 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∃ A : PulseBank,
      (∀ i, (A.duration i:ℝ) ≤ c/2) ∧ A.normBound ≤ C*L^2 ∧
      ∀ {n : ℕ} (U : NormalizedUnit n 1) (x : Control n) (j : Fin 2) (g : Upper.CState n → ℂ)
        (B : ℝ), 0 < B → DifferentiableOn ℂ g (ball (Upper.complexify x.val) (2*r)) →
        (∀ z ∈ ball (Upper.complexify x.val) (2*r), ‖g z‖ ≤ B) →
        ‖Upper.derivAlong U j g (Upper.complexify x.val) -
          A.sample U j (fun z => g (Upper.complexify z.val)) x‖ ≤ (2*B/c)*(Real.exp (-L)/64) := by
  obtain ⟨C,hC,H⟩ := directional_sampler hr hr' hc hsize
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [H] with L hL
  obtain ⟨N,d,w,hd,hw,hacc⟩ := hL
  let A : PulseBank := ⟨N,fun i => ⟨d i,(hd i).1⟩,fun i => w i⟩
  refine ⟨A,fun i => (hd i).2,?_,?_⟩
  · change 2*(∑ i : Fin N, |w i.val|) ≤ _
    rw [Fin.sum_univ_eq_sum_range (fun i => |w i|) N]
    linarith only [hw]
  · intro n U x j g B hB hg hb
    let D (l : Fin 2) := fderiv ℂ g (Upper.complexify x.val) (Upper.complexify (U.field x.val (probeInput l)))
    let H (l : Fin 2) (i : Fin N) := g (Upper.complexify (A.next U x l i).val)
    let Y (l : Fin 2) := ∑ i : Fin N, (w i.val:ℂ)*H l i
    have herr (l : Fin 2) : ‖D l-Y l‖ ≤ (B/c)*(Real.exp (-L)/64) := by
      have e := hacc U x (probeInput l) g B hB hg hb
      rw [← Fin.sum_univ_eq_sum_range (fun i => (w i:ℂ)*g (Upper.complexify (constantPulse U x (probeInput l) (d i)))) N] at e
      exact e
    have he : A.sample U j (fun z => g (Upper.complexify z.val)) x = ∑ l : Fin 2, (probeSign j l:ℂ)*Y l := by
      unfold PulseBank.sample
      apply Finset.sum_congr rfl
      intro l _
      simp only [Y,Finset.mul_sum,Complex.ofReal_mul,H,A]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [probe_field_formula,he,←Finset.sum_sub_distrib]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _l : Fin 2, (B/c)*(Real.exp (-L)/64) := by
            apply Finset.sum_le_sum
            intro l _
            change ‖(probeSign j l:ℂ)*D l-(probeSign j l:ℂ)*Y l‖ ≤ _
            rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
            exact (mul_le_of_le_one_left (norm_nonneg _) (probeSign_bound j l)).trans (herr l)
      _ = _ := by simp; ring

end PredictiveMemory.Cubic
