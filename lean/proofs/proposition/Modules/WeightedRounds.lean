import SegmentCycles

open SimpleGraph

namespace ZhanLongest

structure WeightedRound {V : Type} (R : V → V → ℤ → Prop) (a : V) where
  tail : List V
  weights : List ℤ
  closed : (a :: tail).getLast? = some a
  nodup : (a :: tail).dropLast.Nodup
  edges : EdgeRun R a tail weights

theorem EdgeRun.prepend_to_last {V : Type} {R : V → V → ℤ → Prop} {a b : V}
    {vertices : List V} {weights : List ℤ} (h : EdgeRun R a vertices weights)
    (hb : (a :: vertices).getLast? = some b) :
    ∀ (newTail : List V) (newWeights : List ℤ), EdgeRun R b newTail newWeights →
      EdgeRun R a (vertices ++ newTail) (weights ++ newWeights) := by
  cases vertices with
  | nil =>
    have hab : a = b := by simpa using hb
    subst b
    cases weights with
    | nil => exact fun _ _ ht => ht
    | cons w ws => exact h.elim
  | cons v l =>
    have hb' : (v :: l).getLast? = some b := by
      have hc : (a :: v :: l).getLast? = some b := by
        exact hb
      simpa using hc
    obtain ⟨inside,he⟩ : ∃ inside, v :: l = inside ++ [b] :=
      ⟨(v :: l).dropLast,(List.dropLast_append_getLast? b (by simp [hb'])).symm⟩
    rw [he] at h ⊢
    intro newTail newWeights ht
    simpa only [List.append_assoc,List.singleton_append] using edgeRun_append a b inside newTail weights newWeights h ht

theorem WeightedRound.rotateAt {V : Type} {R : V → V → ℤ → Prop}
    {a s : V} (D : WeightedRound R a) (hs : s ∈ (a :: D.tail).dropLast) :
    ∃ E : WeightedRound R s, E.weights.sum = D.weights.sum ∧
      (s :: E.tail).dropLast.Perm (a :: D.tail).dropLast := by
  by_cases he : s = a
  · subst s
    exact ⟨D,rfl,List.Perm.refl _⟩
  have hs' : s ∈ D.tail := (List.mem_cons.mp (List.mem_of_mem_dropLast hs)).resolve_left he
  obtain ⟨L,T,ht⟩ := List.append_of_mem hs'
  have hd := D.edges
  rw [ht] at hd
  obtain ⟨u,v,hw,hu,hv⟩ := EdgeRun.split_prefix L T _ hd
  have hT : (s :: T).getLast? = some a := by
    have hc := D.closed
    rw [ht,← List.cons_append,List.getLast?_append,List.getLast?_cons,Option.some_or] at hc
    simpa [List.getLast?_cons] using hc
  have hn : s :: T = (s :: T).dropLast ++ [a] :=
    (List.dropLast_append_getLast? a (by simp [hT])).symm
  have hperm : (s :: (T ++ (L ++ [s]))).dropLast.Perm (a :: D.tail).dropLast := by
    have lhs : (s :: (T ++ (L ++ [s]))).dropLast = (s :: T) ++ L := by
      rw [show s :: (T ++ (L ++ [s])) = ((s :: T) ++ L) ++ [s] by
        simp [List.cons_append,List.append_assoc],List.dropLast_concat]
    rw [lhs,ht,hn]
    rw [show a :: (L ++ ((s :: T).dropLast ++ [a])) =
      ((a :: L) ++ (s :: T).dropLast) ++ [a] by simp [List.cons_append,List.append_assoc],
      List.dropLast_concat]
    simpa only [List.append_assoc,List.singleton_append] using
      (List.perm_append_comm (l₁ := (s :: T).dropLast) (l₂ := a :: L))
  refine ⟨⟨T ++ (L ++ [s]),v ++ u,?_,hperm.nodup_iff.mpr D.nodup,
    hv.prepend_to_last hT _ _ hu⟩,?_,hperm⟩
  · rw [show s :: (T ++ (L ++ [s])) = ((s :: T) ++ L) ++ [s] by
      simp [List.cons_append,List.append_assoc], List.getLast?_concat]
  · rw [hw,List.sum_append,List.sum_append,add_comm]

theorem detour_weighted_round {V : Type} {G : SimpleGraph V}
    {a b : V} {P : G.Walk a b} (hp : P.IsPath) (c : ℤ) :
    ∃ D : WeightedRound (closingRelation G a b (c-P.length)) a,
      (a :: D.tail).dropLast = P.support ∧ D.weights.sum = c := by
  let R := closingRelation G a b (c-P.length)
  let w : ℤ := c-P.length
  have hP := Walk.replicate_edgeRun (R := R) (fun _ _ h => Or.inl ⟨h,rfl⟩) P
  have hlast : (a :: P.support.tail).getLast? = some b := by
    rw [P.cons_tail_support,List.getLast?_eq_some_getLast P.support_ne_nil,P.getLast_support]
  let D : WeightedRound R a :=
    ⟨P.support.tail ++ [a],List.replicate P.length 1 ++ [w],by
      rw [← List.cons_append,List.getLast?_concat],by
      rw [← List.cons_append,List.dropLast_concat,P.cons_tail_support]
      exact hp.support_nodup,
    hP.prepend_to_last hlast _ _ ⟨Or.inr ⟨Or.inr ⟨rfl,rfl⟩,rfl⟩,trivial⟩⟩
  refine ⟨D,?_,?_⟩
  · change (a :: (P.support.tail ++ [a])).dropLast = P.support
    rw [← List.cons_append,List.dropLast_concat,P.cons_tail_support]
  · change (List.replicate P.length (1 : ℤ) ++ [w]).sum = c
    simp [w]

theorem cycle_weighted_round {V : Type} {G : SimpleGraph V}
    {a b v : V} {C : G.Walk v v} (hc : C.IsCycle) (w : ℤ) :
    ∃ D : WeightedRound (closingRelation G a b w) v,
      (∀ z, z ∈ (v :: D.tail).dropLast ↔ z ∈ C.support) ∧
      D.weights.sum = (C.length : ℤ) := by
  have run := Walk.replicate_edgeRun (R := closingRelation G a b w)
    (fun _ _ h => Or.inl ⟨h,rfl⟩) C
  let D : WeightedRound (closingRelation G a b w) v :=
    ⟨C.support.tail,List.replicate C.length 1,
    by rw [C.cons_tail_support,List.getLast?_eq_some_getLast C.support_ne_nil,C.getLast_support],
    by rw [C.cons_tail_support]; exact hc.nodup_dropLast_support,run⟩
  refine ⟨D,?_,by simp [D]⟩
  intro z
  change z ∈ (v :: C.support.tail).dropLast ↔ z ∈ C.support
  rw [C.cons_tail_support]
  have hperm := C.tail_support_perm_dropLast_support
  constructor
  · exact List.mem_of_mem_dropLast
  · intro hz
    apply hperm.mem_iff.mp
    rw [← C.cons_tail_support] at hz
    rcases List.mem_cons.mp hz with rfl | hz
    · rw [← C.support_tail_of_not_nil hc.not_nil]
      exact C.tail.end_mem_support
    · exact hz

end ZhanLongest
