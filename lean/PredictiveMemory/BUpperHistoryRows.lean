import PredictiveMemory.BUpperCellComparison

/-! Finite signed rows of actual histories. Each pulse tree, coarse program
and projected group has a common continuation and an explicit variation. -/
noncomputable section
open Set Finset Metric
open scoped NNReal Topology
namespace PredictiveMemory.Cubic

def appendBlock {m : ℕ} (c : History m) (b : Upper.Block m) : History m :=
  ⟨c.1+b.duration, historyOf (c.1+b.duration) (concat c.1 c.2 b.input)⟩

theorem jointReached_append {n m : ℕ} (P : Ensemble n m) (c : History m) (b : Upper.Block m) (i : Fin P.population) :
    jointReached P (appendBlock c b) i = Upper.advance (P.unit i) b (jointReached P c i) := by
  let U := P.unit i
  let u := concat c.1 c.2 b.input
  let t := c.1+b.duration
  have e := LowerPulse.concat_at_cut U t (historyOf t u) (Upper.shiftInput u t)
  rw [Upper.concat_shift] at e
  apply Subtype.ext
  exact e.symm.trans (LowerPulse.concat_state U c.1 c.2 b.input b.duration)

theorem test_append {n m : ℕ} (P : Ensemble n m) (c : History m) (b : Upper.Block m) (τ : Observation m) :
    test P τ (appendBlock c b) = test P (prependObservation b τ) c := by
  simp only [← jointTest_reached,jointTest,unitTest_prepend,jointReached_append]

abbrev HistoryRow := List (ℝ × History 1)

namespace HistoryRow

def read (r : HistoryRow) (f : History 1 → ℝ) : ℝ := (r.map (fun a => a.1*f a.2)).sum

def variation (r : HistoryRow) : ℝ := (r.map (fun a => |a.1|)).sum

def scale (k : ℝ) (r : HistoryRow) : HistoryRow := r.map (fun a => (k*a.1,a.2))

theorem read_append (r s : HistoryRow) (f : History 1 → ℝ) : read (r++s) f = read r f+read s f := by simp [read]

theorem read_scale (k : ℝ) (r : HistoryRow) (f : History 1 → ℝ) : read (scale k r) f = k*read r f := by
  induction r with
  | nil => simp [read,scale]
  | cons a r ih => simp only [read,scale,List.map_cons,List.sum_cons] at ih ⊢; rw [ih]; ring

theorem variation_append (r s : HistoryRow) : variation (r++s) = variation r + variation s := by simp [variation]

theorem variation_scale (k : ℝ) (r : HistoryRow) : variation (scale k r) = |k| *variation r := by
  induction r with
  | nil => simp [scale,variation]
  | cons a r ih => simp only [variation,scale,List.map_cons,List.sum_cons] at ih ⊢; rw [abs_mul,ih,mul_add]

def combine {N : ℕ} (p : Fin N → ℝ) (row : Fin N → HistoryRow) : HistoryRow :=
  (List.ofFn (fun i => scale (p i) (row i))).flatten

private theorem read_flatten (r : List HistoryRow) (f : History 1 → ℝ) :
    read r.flatten f = (r.map (fun s => read s f)).sum := by
  induction r with
  | nil => rfl
  | cons s r ih => simp only [List.flatten_cons,List.map_cons,List.sum_cons,read_append,ih]

private theorem variation_flatten (r : List HistoryRow) :
    variation r.flatten = (r.map variation).sum := by
  induction r with
  | nil => rfl
  | cons s r ih => simp only [List.flatten_cons,List.map_cons,List.sum_cons,variation_append,ih]

theorem read_combine {N : ℕ} (p : Fin N → ℝ) (row : Fin N → HistoryRow) (f : History 1 → ℝ) :
    read (combine p row) f = ∑ i, p i * read (row i) f := by
  simp [combine,read_flatten,List.map_ofFn,Function.comp_def,read_scale,List.sum_ofFn]

theorem variation_combine {N : ℕ} (p : Fin N → ℝ) (row : Fin N → HistoryRow) :
    variation (combine p row) = ∑ i, |p i| * variation (row i) := by
  simp [combine,variation_flatten,List.map_ofFn,Function.comp_def,variation_scale,List.sum_ofFn]

def pulse (A : PulseBank) : List (Fin 2) → History 1 → HistoryRow
  | [],c => [(1,c)]
  | j::w,c => combine (fun l => probeSign j l) (fun l =>
      combine A.weight (fun i => pulse A w (appendBlock c (A.block l i))))

theorem pulse_read {n : ℕ} (P : Ensemble n 1) (A : PulseBank) (w : List (Fin 2)) (c : History 1) (τ : Observation 1) :
    read (pulse A w c) (test P τ) = A.query w (fun ξ => test P ξ c) τ := by
  induction w generalizing c with
  | nil => simp [pulse,read,PulseBank.query]
  | cons j w ih =>
    simp only [pulse,read_combine,ih,PulseBank.query,Finset.mul_sum,test_append,mul_assoc]

theorem pulse_mass (A : PulseBank) (w : List (Fin 2)) (c : History 1) : variation (pulse A w c) = A.mass w := by
  induction w generalizing c with
  | nil => norm_num [pulse,variation,PulseBank.mass]
  | cons j w ih => simp only [pulse,variation_combine,ih,PulseBank.mass,abs_mul,mul_assoc,Finset.mul_sum]

end HistoryRow
end PredictiveMemory.Cubic
