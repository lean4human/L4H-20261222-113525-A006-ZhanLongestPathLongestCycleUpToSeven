import ConnectorPieces

namespace ZhanLongest

structure TrackSegment (V : Type) where
  first : V
  last : V
  piece : ExchangePiece V

def TrackSegment.prefixVertices {V : Type} (p : TrackSegment V) : List V :=
  p.first :: p.piece.interior

inductive Segments {V : Type} (R : V → V → ℤ → Prop) (S : Set V) :
    V → V → List V → List ℤ → List (TrackSegment V) → Prop
  | nil (a : V) : Segments R S a a [] [] []
  | cons {a b c : V} {inside vertices : List V} {weights rest : List ℤ}
      {segments : List (TrackSegment V)}
      (ha : a ∈ S) (hb : b ∈ S) (hint : ∀ x ∈ inside, x ∉ S)
      (hpath : EdgeRun R a (inside ++ [b]) weights)
      (tail : Segments R S b c vertices rest segments) :
      Segments R S a c (inside ++ b :: vertices) (weights ++ rest)
        (⟨a,b,⟨inside,weights⟩⟩ :: segments)

theorem EdgeRun.length_eq {V : Type} {R : V → V → ℤ → Prop}
    {a : V} {vertices : List V} {weights : List ℤ} (h : EdgeRun R a vertices weights) :
    weights.length = vertices.length := by
  have he := ((edgeRun_iff _ _ _ _).mp h).1
  simp only [List.length_cons] at he
  omega

theorem EdgeRun.split_prefix {V : Type} {R : V → V → ℤ → Prop} {a b : V}
    (inside after : List V) (weights : List ℤ) (h : EdgeRun R a (inside ++ b :: after) weights) :
    ∃ left right, weights = left ++ right ∧
      EdgeRun R a (inside ++ [b]) left ∧ EdgeRun R b after right := by
  induction inside generalizing a weights with
  | nil =>
    cases weights with
    | nil => exact h.elim
    | cons x tail => exact ⟨[x],tail,rfl,⟨h.1,trivial⟩,h.2⟩
  | cons u tl ih =>
    cases weights with
    | nil => exact h.elim
    | cons x tail =>
      obtain ⟨L,T,he,hL,hT⟩ := ih tail h.2
      exact ⟨x :: L,T,by simp [he],⟨h.1,hL⟩,hT⟩

theorem first_marked {V : Type} {S : Set V} {l : List V} (hex : ∃ x ∈ l, x ∈ S) :
    ∃ before b after, l = before ++ b :: after ∧ b ∈ S ∧ ∀ x ∈ before, x ∉ S := by
  classical
  induction l with
  | nil => simp at hex
  | cons a l ih =>
    by_cases h : a ∈ S
    · exact ⟨[],a,l,rfl,h,by simp⟩
    · obtain ⟨z,hz,hzs⟩ := hex
      have hz' : z ∈ l := (List.mem_cons.mp hz).resolve_left (fun he => h (he ▸ hzs))
      obtain ⟨p,b,q,he,hb,hp⟩ := ih ⟨z,hz',hzs⟩
      exact ⟨a :: p,b,q,congrArg (List.cons a) he,hb,by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h
        · exact hp x hx⟩

theorem Segments.exists_of_run {V : Type} {R : V → V → ℤ → Prop} {S : Set V}
    {a b : V} {l : List V} {w : List ℤ}
    (ha : a ∈ S) (hb : b ∈ S) (hl : (a :: l).getLast? = some b) (hw : EdgeRun R a l w) :
    ∃ P, Segments R S a b l w P := by
  induction hn : l.length using Nat.strong_induction_on generalizing a l w with
  | h n ih =>
    cases l with
    | nil =>
      have hab : a = b := by simpa using hl
      subst b
      cases w with
      | nil => exact ⟨[],.nil a⟩
      | cons x w => exact hw.elim
    | cons z l =>
      have he : (z :: l).getLast? = some b := by simpa using hl
      obtain ⟨inside,m,after,hm,hmS,hins⟩ := first_marked
        (S := S) ⟨b,List.mem_of_getLast? he,hb⟩
      rw [hm] at hw he hn ⊢
      obtain ⟨left,right,rfl,hleft,hright⟩ := EdgeRun.split_prefix inside after _ hw
      have htail : (m :: after).getLast? = some b := by
        simpa only [List.getLast?_append, List.getLast?_cons, Option.some_or]
          using he
      have hlen : after.length < n := by simp at hn; omega
      obtain ⟨P,hP⟩ := ih after.length hlen hmS htail hright rfl
      exact ⟨⟨a,m,⟨inside,left⟩⟩ :: P,.cons ha hmS hins hleft hP⟩

theorem Segments.vertices {V : Type} {R : V → V → ℤ → Prop} {S : Set V}
    {a b : V} {l : List V} {w : List ℤ} {P : List (TrackSegment V)}
    (h : Segments R S a b l w P) :
    a :: l = P.flatMap TrackSegment.prefixVertices ++ [b] := by
  induction h with
  | nil => rfl
  | @cons a b c inside vertices weights rest P ha hb hi hp tail ih =>
    simpa [TrackSegment.prefixVertices,List.append_assoc] using
      congrArg (fun q => a :: (inside ++ q)) ih

theorem Segments.weight_sum {V : Type} {R : V → V → ℤ → Prop} {S : Set V}
    {a b : V} {l : List V} {w : List ℤ} {P : List (TrackSegment V)}
    (h : Segments R S a b l w P) :
    w.sum = (P.map fun p => p.piece.weights.sum).sum := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ ih => simp [List.sum_append,ih]

theorem Segments.members {V : Type} {R : V → V → ℤ → Prop} {S : Set V}
    {a b : V} {l : List V} {w : List ℤ} {P : List (TrackSegment V)}
    (h : Segments R S a b l w P) :
    ∀ p ∈ P, p.first ∈ S ∧ p.last ∈ S ∧
      (∀ x ∈ p.piece.interior, x ∉ S) ∧
      exchangeEdgeChain R (exchangeVertices p.first p.last p.piece) p.piece.weights := by
  induction h with
  | nil => simp
  | cons ha hb hn hw _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨ha,hb,hn,(edgeRun_iff _ _ _ _).mp hw⟩
    · exact ih p hp

private theorem firsts_filter {V : Type} {R : V → V → ℤ → Prop} {S : Set V}
    [DecidablePred (· ∈ S)] {a b : V} {l : List V} {w : List ℤ} {P : List (TrackSegment V)}
    (h : Segments R S a b l w P) :
    (P.flatMap TrackSegment.prefixVertices).filter (fun x => decide (x ∈ S)) =
      P.map TrackSegment.first := by
  induction h with
  | nil => rfl
  | @cons a b c inside vertices weights rest P ha hb hi hp tail ih =>
    have hnil : List.filter (fun x => decide (x ∈ S)) inside = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      simpa using hi x hx
    simp [TrackSegment.prefixVertices,ha,hnil,ih]

theorem Segments.firsts {V : Type} {R : V → V → ℤ → Prop} {S : Set V}
    [DecidablePred (· ∈ S)] {a b : V} {l : List V} {w : List ℤ} {P : List (TrackSegment V)}
    (h : Segments R S a b l w P) :
    (a :: l).dropLast.filter (fun x => decide (x ∈ S)) = P.map TrackSegment.first := by
  rw [h.vertices,List.dropLast_concat]
  exact firsts_filter h

theorem Segments.endpoints {V : Type} {R : V → V → ℤ → Prop} {S : Set V}
    {a b : V} {l : List V} {w : List ℤ} {P : List (TrackSegment V)}
    (h : Segments R S a b l w P) :
    (P.map fun p => (p.first,p.last)) = (P.map TrackSegment.first).zip
      ((P.map TrackSegment.first).drop 1 ++ [b]) ∧
    (P ≠ [] → (P.map TrackSegment.first).head? = some a) := by
  induction h with
  | nil => simp
  | @cons a b c inside vertices weights rest P ha hb hi hp tail ih =>
    refine ⟨?_,by simp⟩
    cases P with
    | nil =>
      cases tail
      rfl
    | cons p P =>
      have he : p.first = b := by simpa using ih.2 (by simp)
      simp only [List.map_cons,List.drop_succ_cons,List.drop_zero,List.cons_append,List.zip_cons_cons]
      rw [he]
      simpa only [List.map_cons,List.drop_succ_cons,List.drop_zero,he] using
        congrArg (List.cons (a,b)) ih.1

theorem Segments.paths {V : Type} {R : V → V → ℤ → Prop} {S : Set V}
    {a b : V} {l : List V} {w : List ℤ} {P : List (TrackSegment V)}
    (h : Segments R S a b l w P)
    (hn : (a :: l).dropLast.Nodup)
    (hne : ∀ p ∈ P, p.first ≠ p.last) :
    ∀ p ∈ P, exchangePath R p.first p.last p.piece := by
  induction h with
  | nil => simp
  | @cons a b c inside vertices weights rest P ha hb hi hp tail ih =>
    have he : (a :: (inside ++ b :: vertices)).dropLast =
        (a :: inside) ++ (b :: vertices).dropLast := by
      rw [tail.vertices,show a :: (inside ++ (List.flatMap TrackSegment.prefixVertices P ++ [c])) =
        ((a :: inside) ++ List.flatMap TrackSegment.prefixVertices P) ++ [c] by
          simp [List.append_assoc,List.cons_append],List.dropLast_concat,List.dropLast_concat]
    rw [he,List.nodup_append'] at hn
    intro p hm
    rcases List.mem_cons.mp hm with rfl | hm
    · refine ⟨?_,(edgeRun_iff _ _ _ _).mp hp⟩
      change ((a :: inside) ++ [b]).Nodup
      apply List.nodup_append'.mpr
      refine ⟨hn.1,by simp,?_⟩
      intro z hz hz'
      have he : z = b := by simpa using hz'
      subst z
      rcases List.mem_cons.mp hz with hz | hz
      · exact hne ⟨a,b,⟨inside,weights⟩⟩ (List.mem_cons_self ..) hz.symm
      · exact hi b hz hb
    · exact ih hn.2.1 (fun p hp => hne p (List.mem_cons_of_mem _ hp)) p hm

theorem Segments.nodup_segments {V : Type} {R : V → V → ℤ → Prop} {S : Set V}
    {a b : V} {l : List V} {w : List ℤ} {P : List (TrackSegment V)}
    (h : Segments R S a b l w P) (hn : (a :: l).dropLast.Nodup) : P.Nodup := by
  classical
  apply List.Nodup.of_map TrackSegment.first
  rw [← h.firsts]
  exact hn.filter _

theorem Segments.interiors_disjoint {V : Type} {R : V → V → ℤ → Prop} {S : Set V}
    {a b : V} {l : List V} {w : List ℤ} {P : List (TrackSegment V)}
    (h : Segments R S a b l w P) (hn : (a :: l).dropLast.Nodup)
    {p q : TrackSegment V} (hp : p ∈ P) (hq : q ∈ P) (hne : p ≠ q) :
    p.piece.interior.Disjoint q.piece.interior := by
  rw [h.vertices,List.dropLast_concat] at hn
  clear h
  induction P with
  | nil => simp at hp
  | cons r P ih =>
    rw [List.flatMap_cons,List.nodup_append'] at hn
    rcases List.mem_cons.mp hp with hpr | hp
    · subst p
      rcases List.mem_cons.mp hq with hqr | hq
      · exact (hne hqr.symm).elim
      · intro z hz hz'
        exact hn.2.2 (List.mem_cons_of_mem _ hz) (List.mem_flatMap.mpr
          ⟨q,hq,List.mem_cons_of_mem _ hz'⟩)
    · rcases List.mem_cons.mp hq with hqr | hq
      · subst q
        intro z hz hz'
        exact hn.2.2 (List.mem_cons_of_mem _ hz') (List.mem_flatMap.mpr
          ⟨p,hp,List.mem_cons_of_mem _ hz⟩)
      · exact ih hn.2.1 hp hq

theorem Segments.closed_endpoints {V : Type} {R : V → V → ℤ → Prop} {S : Set V}
    {a : V} {l : List V} {w : List ℤ} {P : List (TrackSegment V)}
    (h : Segments R S a a l w P) :
    P.map (fun p => (p.first,p.last)) =
      (P.map TrackSegment.first).zip ((P.map TrackSegment.first).rotate 1) := by
  cases P with
  | nil => rfl
  | cons p P =>
    have hfirst : p.first = a := by simpa using h.endpoints.2 (by simp)
    simpa [List.rotate_cons_succ,hfirst] using h.endpoints.1

theorem Segments.closed_distinct {V : Type} {R : V → V → ℤ → Prop} {S : Set V}
    {a : V} {l : List V} {w : List ℤ} {P : List (TrackSegment V)}
    (h : Segments R S a a l w P) (hn : (a :: l).dropLast.Nodup) (hsize : 2 ≤ P.length) :
    ∀ p ∈ P, p.first ≠ p.last := by
  classical
  let sites := P.map TrackSegment.first
  have hsites : sites.Nodup := by
    rw [show sites = P.map TrackSegment.first from rfl, ← h.firsts]
    exact hn.filter _
  have hlen : sites.length = P.length := List.length_map _
  intro p hp he
  obtain ⟨i,hi,hiP⟩ := List.mem_iff_getElem.mp hp
  have hiS : i < sites.length := by omega
  have hiZ : i < (sites.zip (sites.rotate 1)).length := by simpa using hiS
  have hm := congrArg (fun s : List (V × V) => s[i]?) h.closed_endpoints
  change (P.map (fun p => (p.first,p.last)))[i]? = (sites.zip (sites.rotate 1))[i]? at hm
  rw [List.getElem?_eq_getElem (by simpa using hi),List.getElem?_eq_getElem hiZ,
    List.getElem_map,List.getElem_zip,List.getElem_rotate,Option.some.injEq,Prod.mk.injEq,hiP,he] at hm
  have eq := hsites.eq_of_getElem_eq hiS (Nat.mod_lt _ (by omega)) (hm.1.symm.trans hm.2)
  by_cases hlt : i+1 < sites.length
  · rw [Nat.mod_eq_of_lt hlt] at eq
    omega
  · have heq : i+1 = sites.length := by omega
    rw [heq,Nat.mod_self] at eq
    omega

end ZhanLongest
