import PredictiveMemory.LowerPhysicalProbes
import PredictiveMemory.LowerAccessScale
import PredictiveMemory.LowerFamilyProbes
import PredictiveMemory.TheoremAProgress

noncomputable section
open Filter Real
open scoped NNReal
namespace PredictiveMemory
open LowerFamily LowerFamily.PulseLift

/-- At every large construction index, the physical scalar plant has
a common-input reading test on all near-origin diameters and an actual
short forward writing test for every joint direction. The parameters
already meet the radius and mean-output budgets. -/
theorem physical_short_experiments (n : ℕ) :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ k : ℕ in atTop, ∃ (hk : 0<k) (η κ : ℝ) (g : ℝ≥0),
      0<η ∧ 0<κ ∧ Nonempty (AccessScales n k η κ (g:ℝ)
        (exp (-(B*(indexDim n k:ℝ)^2*k)))) ∧
      (∀ ξ₀ : LowerFamily.Units n k, WritingOracle hk ξ₀ η κ g) ∧ SegmentSeparation n k hk η κ := by
  let ζ := componentAccuracy n
  have hζ := componentAccuracy_pos n
  obtain ⟨c,D,K₀,hc,_,_,hprobe⟩ := probe_families n (show 0<ζ/8 by positivity)
  let K := max K₀ (c+6)
  obtain ⟨C,hC,hfam⟩ := hprobe K (le_max_left ..)
  obtain ⟨B,hB,hs⟩ := access_scales (n:=n) hc (show 0<C+1 by linarith)
    (Nat.cast_nonneg (α:=ℝ) D) (K:=K) (le_max_right ..)
  refine ⟨B,hB,?_⟩
  filter_upwards [hfam,hs,simultaneous_margins n C] with k hF hA hm
  obtain ⟨hk,hF⟩ := hF
  let d : ℝ := indexDim n k
  let η := exp (-(c*d))
  let κ := exp (-((C+1)*d^2*k))
  let budget := exp (C*d^2*k)
  let g : ℝ≥0 := ⟨(D:ℝ)*d*k*exp (-(K*d)),by dsimp [d]; positivity⟩
  let signal := exp (-(B*d^2*k))
  change Nonempty (AccessScales n k η κ (g:ℝ) signal) at hA
  obtain ⟨A⟩ := hA
  have F : ProbeFamilies (n:=n) hk η budget (g:ℝ) (ζ/8) := by
    dsimp only at hF
    push_cast at hF
    exact hF
  have reader : SegmentSeparation n k hk η κ := F.separate (g:=g) hζ (exp_pos _).le (exp_pos _).le hm.2.1
    A.read_time.2 A.read_time.1
  exact ⟨hk,η,κ,g,exp_pos _,exp_pos _,⟨A⟩,
    fun ξ₀ => F.writing (g:=g) ξ₀ hζ (exp_pos _).le (exp_pos _).le hm.2.2,reader⟩

/-- On the physical sign-coded scalar family the proof reduces to the
endpoint reachability of the fixed-switch writer for its selected oracle. -/
theorem theoremA_of_physical_writer
    (writer : ∀ {n k : ℕ} (hk : 0<k) (ξ₀ : Units n k) {η κ signal : ℝ} {g : ℝ≥0},
      0<η → 0<κ → (A : AccessScales n k η κ (g:ℝ) signal) → WritingOracle hk ξ₀ η κ g →
      Nonempty (WritableBall n k hk A.R η)) : TheoremA := by
  apply theoremA_of_physical_spheres
  intro n
  obtain ⟨B,hB,hfamily⟩ := physical_short_experiments n
  refine ⟨B,hB,?_⟩
  filter_upwards [hfamily] with k hf
  obtain ⟨hk,η,κ,g,hη,hκ,⟨A⟩,horacle,reader⟩ := hf
  let ξ₀ : Units n k := fun _ => true
  obtain ⟨ball⟩ := writer hk ξ₀ hη hκ A (horacle ξ₀)
  exact ⟨hk,A.R*κ/(N n k:ℝ),A.signal_le,sphere_of_ball A.hR ball reader⟩

end PredictiveMemory
