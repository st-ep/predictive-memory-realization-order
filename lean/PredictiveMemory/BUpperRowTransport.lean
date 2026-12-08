import PredictiveMemory.BUpperGroupProjection

/-! Positive mixtures of genuine coarse waveforms transport signed rows.
Every previous projection is tested only by prepended future observations,
so telescoping the next cell adds just that cell's error. -/
noncomputable section
open Finset Set Metric
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

structure CoarseMixture where
  N : ℕ
  block : Fin N → Upper.Block 1
  weight : Fin N → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  probability : ∑ i, weight i=1

namespace HistoryRow

def pushBlock (b : Upper.Block 1) (r : HistoryRow) : HistoryRow := r.map (fun a => (a.1,appendBlock a.2 b))

def push (m : CoarseMixture) (r : HistoryRow) : HistoryRow := combine m.weight (fun i => pushBlock (m.block i) r)

theorem read_pushBlock {n : ℕ} (P : Ensemble n 1) (r : HistoryRow) (b : Upper.Block 1) (τ : Observation 1) :
    read (pushBlock b r) (test P τ) = read r (test P (prependObservation b τ)) := by
  simp [read,pushBlock,test_append,Function.comp_def]

theorem read_push {n : ℕ} (P : Ensemble n 1) (r : HistoryRow) (m : CoarseMixture) (τ : Observation 1) :
    read (push m r) (test P τ) = ∑ i, m.weight i * read r (test P (prependObservation (m.block i) τ)) := by
  simp only [push,read_combine,read_pushBlock]

theorem variation_pushBlock (b : Upper.Block 1) (r : HistoryRow) : variation (pushBlock b r) = variation r := by
  simp [variation,pushBlock,Function.comp_def]

theorem variation_push (m : CoarseMixture) (r : HistoryRow) : variation (push m r) = variation r := by
  simp only [push,variation_combine,variation_pushBlock,abs_of_nonneg (m.nonneg _),←Finset.sum_mul,m.probability,one_mul]

theorem push_distance {n : ℕ} (P : Ensemble n 1) (r s : HistoryRow) (m : CoarseMixture) {E : ℝ}
    (he : ∀ τ, |read r (test P τ)-read s (test P τ)| ≤ E) (τ : Observation 1) :
    |read (push m r) (test P τ)-read (push m s) (test P τ)| ≤ E := by
  rw [read_push,read_push,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i, m.weight i*E := by
          apply Finset.sum_le_sum
          intro i _
          rw [←mul_sub,abs_mul,abs_of_nonneg (m.nonneg i)]
          exact mul_le_mul_of_nonneg_left (he _) (m.nonneg i)
    _ = _ := by rw [←Finset.sum_mul,m.probability,one_mul]

def pushMany (r : HistoryRow) : List CoarseMixture → HistoryRow
  | [] => r
  | m::l => pushMany (push m r) l

theorem suffix_distance {n : ℕ} (P : Ensemble n 1) (r s : HistoryRow) (l : List CoarseMixture) {E : ℝ}
    (he : ∀ τ, |read r (test P τ)-read s (test P τ)| ≤ E) (τ : Observation 1) :
    |read (pushMany r l) (test P τ)-read (pushMany s l) (test P τ)| ≤ E := by
  induction l generalizing r s with
  | nil => exact he τ
  | cons m l ih => exact ih _ _ (push_distance P r s m he)

def atoms {N : ℕ} (μ : State N) (c : Fin N → History 1) : HistoryRow :=
  combine μ (fun i => [(1,c i)])

theorem read_atoms {N : ℕ} (μ : State N) (c : Fin N → History 1) (f : History 1 → ℝ) :
    read (atoms μ c) f = atomRead μ (fun i => f (c i)) := by
  rw [atoms,read_combine]
  simp [read,atomRead]

theorem loaded_group_distance {n : ℕ} {P : Ensemble n 1} {δ σ : ℝ} {T : ℝ≥0} {a b : Past 1 T}
    (lib : ChordLibrary P δ a b) (hδ : 0 ≤ δ) (r : HistoryRow) (row : Bool → State lib.N)
    (hdec : ∀ sign (τ : Observation 1), let m := project lib.exactWeights sign r
      |atomRead m (fun i => test P τ (lib.history i)) - atomRead (row sign) (fun i => test P τ (lib.history i))| ≤
        2*δ*(∑ i,m i)+σ) (l : List CoarseMixture) (τ : Observation 1) :
    let stored := atoms (row true) lib.history ++ scale (-1) (atoms (row false) lib.history)
    |read (pushMany r l) (test P τ) - read (pushMany stored l) (test P τ)| ≤ 12*δ*variation r+2*σ := by
  apply suffix_distance
  intro ξ
  simpa only [read_append,read_scale,read_atoms,neg_one_mul,←sub_eq_add_neg] using compressed_group lib hδ r row hdec ξ

/-- The physical current history, selected coarse program and signed correction
for each observed part of a window. The per-cell estimates compare the coarse
operator at the *true entry*. They never apply a new error to an old correction. -/
structure WindowCell where
  program : Upper.Block 1
  mixture : CoarseMixture
  correction : HistoryRow
  allowance : ℝ

def trueEnd (c : History 1) : List WindowCell → History 1
  | [] => c
  | a::l => trueEnd (appendBlock c a.program) l

def estimatedEnd (r : HistoryRow) : List WindowCell → HistoryRow
  | [] => r
  | a::l => estimatedEnd (push a.mixture r ++ a.correction) l

def CorrectCells {n : ℕ} (P : Ensemble n 1) (c : History 1) : List WindowCell → Prop
  | [] => True
  | a::l => (∀ τ, |test P τ (appendBlock c a.program) -
      (read (push a.mixture [(1,c)]) (test P τ)+read a.correction (test P τ))| ≤ a.allowance) ∧
      CorrectCells P (appendBlock c a.program) l

theorem window_telescope {n : ℕ} (P : Ensemble n 1) (c : History 1) (r : HistoryRow) (l : List WindowCell)
    (h : CorrectCells P c l) {E : ℝ} (he : ∀ ξ, |test P ξ c-read r (test P ξ)| ≤ E) (τ : Observation 1) :
    |test P τ (trueEnd c l)-read (estimatedEnd r l) (test P τ)| ≤ E + (l.map WindowCell.allowance).sum := by
  induction l generalizing E r c with
  | nil => simpa [trueEnd,estimatedEnd] using he τ
  | cons a l ih =>
    obtain ⟨h₁,h₂⟩ := h
    have e (ξ : Observation 1) : |test P ξ (appendBlock c a.program) - read (push a.mixture r ++ a.correction) (test P ξ)| ≤ E+a.allowance := by
      rw [read_append]
      apply (abs_sub_le _ (read (push a.mixture [(1,c)]) (test P ξ)+read a.correction (test P ξ)) _).trans
      rw [add_sub_add_right_eq_sub]
      apply (add_le_add (h₁ ξ) _).trans_eq (add_comm _ _)
      exact push_distance P [(1,c)] r a.mixture (fun η => by simpa [read] using he η) ξ
    exact (ih _ _ h₂ e).trans_eq (by simp [add_assoc])

end HistoryRow
end PredictiveMemory.Cubic
