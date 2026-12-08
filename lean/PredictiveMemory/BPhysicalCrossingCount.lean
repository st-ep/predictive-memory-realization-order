import PredictiveMemory.BPhysicalReturnGeometry

/-! Positive crossings cannot accumulate, including during an arbitrary return
or a hold. The time-bin injection gives a bound linear in the span length. -/
noncomputable section
open Set Real
namespace PredictiveMemory.BPhysical.ReturnGeometry.Crossing
open CubicExperiment
variable {u : Input 1} {a b L R c : ℝ}

theorem strictlyForward (C : Crossing u a b L R c) (hc : 0 < c) :
    StrictMonoOn (position u) (Icc C.entry C.exitTime) := by
  intro p hp q hq hpq
  have := move u hpq.le fun r hr => C.forward r ⟨hp.1.trans hr.1,hr.2.trans hq.2⟩
  nlinarith [mul_pos hc (sub_pos.mpr hpq)]

theorem entry_injective (hc : 0 < c) : Function.Injective (@entry u a b L R c) := by
  intro C D h
  have exitEq : C.exitTime = D.exitTime := by
    by_contra hx
    have aux (C D : Crossing u a b L R c) (h : C.entry = D.entry) (he : C.exitTime < D.exitTime) : False := by
      have v := D.strictlyForward hc ⟨h ▸ C.ordered.le,he.le⟩ (right_mem_Icc.mpr D.ordered.le) he
      rw [C.right,D.right] at v; exact v.false
    rcases lt_or_gt_of_ne hx with he | he
    · exact aux C D h he
    · exact aux D C h.symm he
  cases C; cases D; cases h; cases exitEq; rfl

theorem disjoint {C D : Crossing u a b L R c} (hc : 0 < c) (h : C ≠ D) :
    Disjoint (Icc C.entry C.exitTime) (Icc D.entry D.exitTime) := by
  have aux (C D : Crossing u a b L R c) (he : C.entry < D.entry) : C.exitTime < D.entry := by
    by_contra! h'
    have v := C.strictlyForward hc (left_mem_Icc.mpr C.ordered.le) ⟨he.le,h'⟩ he
    rw [C.left,D.left] at v; exact v.false
  apply Set.disjoint_left.mpr
  intro q hq hq'
  rcases lt_or_gt_of_ne (fun he => h (entry_injective hc he)) with he | he
  · linarith [aux C D he,hq.2,hq'.1]
  · linarith [aux D C he,hq'.2,hq.1]

theorem entry_gap (C D : Crossing u a b L R c) (ha : 0 ≤ a) (hc : 0 < c)
    (he : C.entry < D.entry) : c/4 < D.entry-C.entry := by
  by_contra! h
  have hv := C.forward _ (left_mem_Icc.mpr C.ordered.le)
  have hm := move u he.le (c:=c/2) fun q hq =>
    speed u (ha.trans C.first) ((ha.trans C.first).trans hq.1) (δ:=c/4)
      (by linarith) (by rw [abs_of_nonneg (sub_nonneg.mpr hq.1)]; linarith [hq.2])
  rw [C.left,D.left] at hm
  nlinarith [mul_pos hc (sub_pos.mpr he)]

def bin (hc : 0 < c) (C : Crossing u a b L R c) : Fin (⌊(b-a)/(c/4)⌋₊+1) :=
  ⟨⌊(C.entry-a)/(c/4)⌋₊,by
    apply Nat.lt_succ_of_le
    exact Nat.floor_mono (div_le_div_of_nonneg_right
      (sub_le_sub_right (C.ordered.le.trans C.last) _) (by positivity))⟩

theorem bin_injective (ha : 0 ≤ a) (hc : 0 < c) :
    Function.Injective (bin (u:=u) (a:=a) (b:=b) (L:=L) (R:=R) hc) := by
  intro C D h
  have eq : ⌊(C.entry-a)/(c/4)⌋₊ = ⌊(D.entry-a)/(c/4)⌋₊ := congrArg Fin.val h
  have gap (C D : Crossing u a b L R c)
      (h : ⌊(C.entry-a)/(c/4)⌋₊ = ⌊(D.entry-a)/(c/4)⌋₊) : D.entry-C.entry < c/4 := by
    have low := Nat.floor_le (div_nonneg (sub_nonneg.mpr C.first) (by positivity : 0 ≤ c/4))
    have high := Nat.lt_floor_add_one ((D.entry-a)/(c/4))
    rw [← h] at high
    have h' : (D.entry-a)/(c/4)-(C.entry-a)/(c/4) < 1 := by linarith
    rw [← sub_div] at h'
    linarith [(div_lt_iff₀ (by positivity : 0 < c/4)).mp h']
  apply entry_injective hc
  exact le_antisymm (le_of_not_gt fun he => (entry_gap D C ha hc he).not_gt (gap D C eq.symm))
    (le_of_not_gt fun he => (entry_gap C D ha hc he).not_gt (gap C D eq))

def fintype (ha : 0 ≤ a) (hc : 0 < c) : Fintype (Crossing u a b L R c) :=
  Fintype.ofInjective _ (bin_injective ha hc)

theorem count (ha : 0 ≤ a) (hc : 0 < c) :
    @Fintype.card (Crossing u a b L R c) (fintype ha hc) ≤ ⌊(b-a)/(c/4)⌋₊+1 := by
  letI : Fintype (Crossing u a b L R c) := fintype ha hc
  exact (Fintype.card_le_of_injective _ (bin_injective ha hc)).trans_eq (Fintype.card_fin _)

end PredictiveMemory.BPhysical.ReturnGeometry.Crossing
