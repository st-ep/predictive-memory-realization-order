import PredictiveMemory.UpperMatrix
import PredictiveMemory.UpperSchedule

/-! An actual common linear block register, including the full analytic
approximation estimate for every normalized unit and every measurable control. -/
noncomputable section
open Set Metric Filter
open scoped NNReal Topology
namespace PredictiveMemory.Upper

local instance {n m p : ℕ} : DecidableEq (Feature n m p) := Classical.decEq _

def featureValues {n m p : ℕ} (U : NormalizedUnit n m) (x : Control n) (c : Feature n m p) : ℝ :=
  (evalFeature U c (complexify x.val)).re

theorem featureValues_cont {n m p : ℕ} (U : NormalizedUnit n m) (c : Feature n m p) :
    Continuous (fun x : Control n => featureValues U x c) := by
  have h : MapsTo (fun x : Control n => complexify x.val) univ (complexTube n (1/4)) :=
    fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (by norm_num)⟩
  have hcx : Continuous (fun x : Control n => complexify x.val) := by
    exact continuous_pi fun i => Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_subtype_val)
  exact Complex.continuous_re.comp (continuousOn_univ.mp ((feature_holo U c).continuousOn.comp hcx.continuousOn h))

theorem word_read {n m p : ℕ} (U : NormalizedUnit n m) (x : Control n) (b : Fin n)
    (w : List (Fin (m+1))) (hw : w.length≤p) :
    msum (featureValues U x) (featureWords p b w) = wordValue U w b x.val := by
  have he := word_as_features U b w hw (mem_iUnion.mpr ⟨x,mem_ball_self (by norm_num)⟩)
  have h := congrArg Complex.reCLM he
  simpa [msum,featureValues,wordValue, ←Complex.re_sum, map_multiset_sum, Multiset.map_map,
    Function.comp_def] using h.symm

theorem record_eq_truncated {n m p : ℕ} (U : NormalizedUnit n m) (x : Control n)
    (b : Fin n) (u : Input m) {z : ℝ → State (MatrixRecord.size (Feature n m p))}
    (hz : Solves (fun v a => MatrixRecord.operator successors a v) u z)
    (h0 : z 0 = MatrixRecord.identity) (k : ℕ) (w : List (Fin (m+1)))
    (hw : k+w.length=p+1) (t : ℝ≥0) :
    MatrixRecord.covector (featureValues U x) (featureWords p b w) (z t) =
      truncated U b u x.val k w t := by
  induction k generalizing w t with
  | zero =>
    rw [word_nilpotent _ _ (by omega)]
    simp [MatrixRecord.covector,truncated]
  | succ k ih =>
    rw [MatrixRecord.covector_integral _ hz _ _ t, h0,MatrixRecord.identity_dual,
      word_read _ _ _ _ (by omega),truncated]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le t.coe_nonneg] at hs
    exact congrArg (fun v : ℝ => channel ((inputRep u).val s) j * v)
      (ih (j::w) (by simp; omega) ⟨s,hs.1⟩)

def matrixDecode {n m p : ℕ} (U : NormalizedUnit n m) (v : State (MatrixRecord.size (Feature n m p)))
    (x : Control n) : State n :=
  fun b => MatrixRecord.covector (featureValues U x) {Sum.inl b} v

theorem matrixDecode_cont {n m p : ℕ} (U : NormalizedUnit n m) :
    Continuous (fun q : State (MatrixRecord.size (Feature n m p)) × Control n => matrixDecode U q.1 q.2) := by
  apply continuous_pi
  intro b
  change Continuous (fun q : State (MatrixRecord.size (Feature n m p)) × Control n => MatrixRecord.covector (featureValues U q.2) ({Sum.inl b} : Multiset (Feature n m p)) q.1)
  simp only [MatrixRecord.covector_apply,msum_singleton]
  exact continuous_finset_sum _ fun c _ => ((featureValues_cont U c).comp continuous_snd).mul
    ((continuous_apply (MatrixRecord.pos c (Sum.inl b))).comp continuous_fst)

/-- The concrete ODE and readout for a block. Dimension is the square of the
number of coordinate and jet features, independent of the population. -/
def matrixBlockScheme (n m p : ℕ) {δ : ℝ} (_hδ : 0≤δ) :
    BlockScheme n m (MatrixRecord.size (Feature n m p)) δ ((640*n*(m+1)*Real.exp 1*δ)^(p+1)) := by
  let S := @successors n m p
  choose z h0 hz using MatrixRecord.exists_record S
  refine ⟨MatrixRecord.identity,MatrixRecord.operator S,MatrixRecord.regular S,MatrixRecord.bound S,
    MatrixRecord.norm_bound S,matrixDecode, matrixDecode_cont, z, hz, h0, ?_⟩
  intro U x u t ht b
  have he := record_eq_truncated U x b u (hz u) (h0 u) (p+1) [] (by simp) t
  change |_ - MatrixRecord.covector _ (featureWords p b []) (z u t)| ≤ _
  rw [he]
  exact (short_block_error U x u t b p).trans (by gcongr)

theorem scheme_dim_bound (n m p : ℕ) :
    MatrixRecord.size (Feature n m p) ≤ (n+(monomials n m (2*p)).card)^2 := by
  simp only [MatrixRecord.size,Feature,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,pow_two]
  gcongr <;> exact product_card_bound _ _ _

end PredictiveMemory.Upper
