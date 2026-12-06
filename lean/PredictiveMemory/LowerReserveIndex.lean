import PredictiveMemory.LowerWriteBaseline

noncomputable section
open Set
open scoped NNReal
namespace PredictiveMemory.LowerPulse

theorem events_older {j : ℕ} (xs : List (WriteCell j)) : eventsOfCells (xs.map older) = eventsOfCells xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨t,b|i⟩ <;> simp [eventsOfCells,older] at ih ⊢ <;> exact ih

theorem reserve_split (ell : ℝ≥0) (s : WritingSchedule) (i : Fin s.length) :
    ∃ l r : List (WriteCell s.length), writeCells ell s = l ++ ⟨ell,.inr i⟩ :: r ∧
      eventsOfCells l = baselineEvents ell (s.drop (i.val+1)) ++ signedEvents s[i] ∧
      ∀ c∈l++r, c.source ≠ .inr i := by
  induction s with
  | nil => exact Fin.elim0 i
  | cons p s ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · let l := (writeCells ell s).map older ++ fixedCells p
      refine ⟨l,[],by simp [l,writeCells],?_,?_⟩
      · change eventsOfCells (_ ++ _) = baselineEvents ell s ++ signedEvents p
        rw [eventsOfCells,List.map_append]
        exact congrArg₂ (· ++ ·) (events_older _) (by simp [fixedCells,signedEvents,List.map_map,Function.comp_def])
      · intro c hc; simp only [List.append_nil,List.mem_append,l] at hc
        rcases hc with hc|hc
        · obtain ⟨⟨t,b|k⟩,_,rfl⟩ := List.mem_map.mp hc <;> simp [older,Fin.succ_ne_zero]
        · obtain ⟨⟨b,t⟩,_,rfl⟩ := List.mem_map.mp hc; simp
    · obtain ⟨l,r,hs,he,hn⟩ := ih j
      let z : WriteCell (s.length+1) := ⟨ell,.inr 0⟩
      refine ⟨l.map older,r.map older ++ fixedCells p ++ [z],?_,?_,?_⟩
      · simp [writeCells,hs,older,List.append_assoc,z]
      · rw [events_older,he]; rfl
      · intro c hc
        simp only [List.mem_append,List.mem_singleton] at hc
        rcases hc with h|((h|h)|rfl)
        · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
          have hb := hn v (List.mem_append_left _ hv)
          rcases v with ⟨t,b|k⟩
          · simp [older]
          · simpa [older] using hb
        · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
          have hb := hn v (List.mem_append_right _ hv)
          rcases v with ⟨t,b|k⟩
          · simp [older]
          · simpa [older] using hb
        · obtain ⟨⟨b,t⟩,_,rfl⟩ := List.mem_map.mp h; simp
        · simp [z,Ne.symm (Fin.succ_ne_zero j)]

theorem frameRows_get {M : ℕ} (w : WritingSchedule → SignedProgram → State M)
    (s : WritingSchedule) (i : Fin s.length) :
    (frameRows w s)[i.val]'(by rw [frameRows_length]; exact i.isLt) =
      w (s.drop (i.val+1)) s[i] := by
  induction s with
  | nil => exact Fin.elim0 i
  | cons p s ih =>
    exact Fin.cases rfl (fun j => by simpa [frameRows] using ih j) i

/-- The amplitude labelled i enters exactly one reserve, after precisely
the physical prefix used to define the corresponding averaged frame row. -/
theorem reserve_prefix_sum (ell : ℝ≥0) (s : WritingSchedule) (j : Fin s.length)
    (w : List ChartEvent → ℝ) :
    let cs := writeCells ell s
    (∑ i : Fin cs.length, if cs[i].source = Sum.inr j then
        (cs[i].duration:ℝ)*w (eventsOfCells (cs.take i.val)) else 0) =
      (ell:ℝ)*w (baselineEvents ell (s.drop (j.val+1)) ++ signedEvents s[j]) := by
  obtain ⟨l,r,hs,hprefix,honly⟩ := reserve_split ell s j
  let cut : Fin (writeCells ell s).length := ⟨l.length,by rw [hs]; simp⟩
  have hmid : (writeCells ell s)[cut] = ⟨ell,.inr j⟩ := by
    change (writeCells ell s)[l.length]'_ = _
    simp [hs]
  have hpref : (writeCells ell s).take cut.val = l := by simp [cut,hs]
  dsimp only
  rw [Finset.sum_eq_single cut]
  · rw [hmid,if_pos rfl,hpref,hprefix]
  · intro b _ hb
    have hv : (writeCells ell s)[b] ∈ l++r := by
      by_cases hbl : b.val<l.length
      · apply List.mem_append_left
        have ee : (writeCells ell s)[b] = l[b.val] := by simp [hs,List.getElem_append_left hbl]
        rw [ee]; apply List.getElem_mem
      · have hne : b.val ≠ l.length := fun e => hb (Fin.ext e)
        have hh : l.length < b.val := by omega
        apply List.mem_append_right
        have ei : (writeCells ell s)[b] = r[b.val-(l.length+1)]'(by
            have e := congrArg List.length hs; simp only [List.length_append,List.length_cons] at e; omega) := by
          change (writeCells ell s)[b.val]'_ = _
          rw [List.getElem_of_eq hs]
          rw [List.getElem_append_right (by omega)]
          rw [List.getElem_cons]
          simp [show b.val-l.length ≠ 0 by omega,Nat.sub_sub]
        rw [ei]; apply List.getElem_mem
    rw [if_neg (honly _ hv)]
  · simp
end PredictiveMemory.LowerPulse
