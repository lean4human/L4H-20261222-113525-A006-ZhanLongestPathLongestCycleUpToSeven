import ExchangeCertificates
import WeightedPieces

namespace ZhanLongest

structure TrackGeometry {V : Type} {t : ℕ} (G : V → V → ℤ → Prop)
    (ends : Fin (2*t) → Fin t × Fin t) where
  site : Fin t → V
  site_inj : Function.Injective site
  piece : Fin (2*t) → ExchangePiece V
  path : ∀ i, exchangePath G (site (ends i).1) (site (ends i).2) (piece i)
  avoids_sites : ∀ i s, site s ∉ (piece i).interior
  disjoint_interiors : ∀ i j, i ≠ j → (piece i).interior.Disjoint (piece j).interior

theorem unorderedEnds_comm {t : ℕ} (a b : Fin t) :
    unorderedEnds a b = unorderedEnds b a := by
  simp [unorderedEnds, min_comm, max_comm]

theorem unorderedEnds_eq_or {t : ℕ} {a b c d : Fin t} (h : unorderedEnds a b = (c,d)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_cases hab : a ≤ b
  · left
    change (min a b, max a b) = (c,d) at h
    rw [min_eq_left hab, max_eq_right hab] at h
    exact Prod.mk.inj h
  · right
    have hba : b ≤ a := le_of_not_ge hab
    change (min a b, max a b) = (c,d) at h
    rw [min_eq_right hba, max_eq_left hba] at h
    exact ⟨(Prod.mk.inj h).2,(Prod.mk.inj h).1⟩

theorem TrackGeometry.oriented {V : Type} {t : ℕ} {G : V → V → ℤ → Prop}
    {ends : Fin (2*t) → Fin t × Fin t}
    (X : TrackGeometry G ends) (hsymm : ∀ a b w, G a b w → G b a w)
    (i : Fin (2*t)) {a b : Fin t} (h : unorderedEnds a b = ends i) :
    ∃ p : ExchangePiece V, exchangePath G (X.site a) (X.site b) p ∧
      (∀ v, v ∈ p.interior ↔ v ∈ (X.piece i).interior) ∧
      p.weights.sum = (X.piece i).weights.sum ∧ p.weights.length = (X.piece i).weights.length := by
  have he : unorderedEnds a b = ((ends i).1,(ends i).2) := h.trans (Prod.eta _).symm
  rcases unorderedEnds_eq_or he with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact ⟨X.piece i, by rw [ha,hb]; exact X.path i, fun _ => Iff.rfl, rfl, rfl⟩
  · refine ⟨⟨(X.piece i).interior.reverse,(X.piece i).weights.reverse⟩, ?_, ?_, ?_, ?_⟩
    · rw [ha,hb]
      exact reverse_piece_path hsymm _ _ (X.piece i) (X.path i)
    · intro v
      exact List.mem_reverse
    · exact List.sum_reverse _
    · exact List.length_reverse

/-- An ordered route retains the track label at every step. -/
inductive SiteRoute {t : ℕ} (ends : Fin (2*t) → Fin t × Fin t) :
    Fin t → List (Fin t) → Fin t → List (Fin (2*t)) → Prop
  | nil (a : Fin t) : SiteRoute ends a [] a []
  | cons {a b c : Fin t} {inner : List (Fin t)} {labels : List (Fin (2*t))}
      (i : Fin (2*t)) : unorderedEnds a b = ends i →
      SiteRoute ends b inner c labels → SiteRoute ends a (b :: inner) c (i :: labels)

theorem SiteRoute.exists_from_pairs {t : ℕ} {ends : Fin (2*t) → Fin t × Fin t}
    (a : Fin t) (rest : List (Fin t)) (labels : List (Fin (2*t)))
    (h : labels.map ends = endPairs false (a :: rest)) :
    ∃ b, SiteRoute ends a rest b labels ∧ (a :: rest).getLast? = some b := by
  induction rest generalizing a labels with
  | nil =>
    cases labels with
    | nil => exact ⟨a,.nil a,rfl⟩
    | cons i labels => simp [endPairs] at h
  | cons b rest ih =>
    cases labels with
    | nil => simp [endPairs] at h
    | cons i labels =>
      have he : endPairs false (a :: b :: rest) =
          unorderedEnds a b :: endPairs false (b :: rest) := by rfl
      rw [he,List.map_cons,List.cons.injEq] at h
      obtain ⟨c,hc,hlast⟩ := ih b labels h.2
      exact ⟨c,.cons i h.1.symm hc, by simpa using hlast⟩

theorem SiteRoute.append_sites {t : ℕ} {ends : Fin (2*t) → Fin t × Fin t}
    {a b : Fin t} {rest : List (Fin t)} {labels : List (Fin (2*t))}
    (R : SiteRoute ends a rest b labels) : ∃ prefixSites, a :: rest = prefixSites ++ [b] := by
  induction R with
  | nil => exact ⟨[],rfl⟩
  | @cons a s b rest labels i he htail ih =>
    obtain ⟨prefixSites,hp⟩ := ih
    exact ⟨a :: prefixSites, congrArg (List.cons a) hp⟩

/-- The prefix lists each traversed site and each track interior, leaving the final site separate. -/
structure ExpandedRoute {V : Type} {t : ℕ} {G : V → V → ℤ → Prop}
    {ends : Fin (2*t) → Fin t × Fin t} (X : TrackGeometry G ends)
    (a b : Fin t) (sites : List (Fin t)) (labels : List (Fin (2*t))) where
  prefixVertices : List V
  weights : List ℤ
  start : (prefixVertices ++ [X.site b]).head? = some (X.site a)
  chain : exchangeEdgeChain G (prefixVertices ++ [X.site b]) weights
  prefix_mem : ∀ v, v ∈ prefixVertices ↔
    (∃ s ∈ sites, X.site s = v) ∨ (∃ i ∈ labels, v ∈ (X.piece i).interior)
  weight_sum : weights.sum = (labels.map fun i => (X.piece i).weights.sum).sum
  weight_count : weights.length = (labels.map fun i => (X.piece i).weights.length).sum

theorem SiteRoute.expand {V : Type} {t : ℕ} {G : V → V → ℤ → Prop}
    {ends : Fin (2*t) → Fin t × Fin t} (X : TrackGeometry G ends)
    (hsymm : ∀ a b w, G a b w → G b a w)
    {a b : Fin t} {rest : List (Fin t)} {labels : List (Fin (2*t))}
    (R : SiteRoute ends a rest b labels) :
    ∃ S, a :: rest = S ++ [b] ∧
      (S.Nodup → labels.Nodup →
        ∃ W : ExpandedRoute X a b S labels, W.prefixVertices.Nodup) := by
  induction R with
  | nil a =>
    let h : ExpandedRoute X a a [] [] := ⟨[],[],rfl,by simp [exchangeEdgeChain],
      by simp, rfl,rfl⟩
    exact ⟨[],rfl,fun _ _ => ⟨h, List.nodup_nil⟩⟩
  | @cons a b c rest labels i hi R ih =>
    obtain ⟨S,hS,hW⟩ := ih
    obtain ⟨p,hp,hpm,hsum,hcount⟩ := X.oriented hsymm i hi
    let prepend (T : ExpandedRoute X b c S labels) : ExpandedRoute X a c (a :: S) (i :: labels) := by
      refine ⟨(X.site a :: p.interior) ++ T.prefixVertices,p.weights ++ T.weights,rfl,?_,?_,?_,?_⟩
      · generalize he : T.prefixVertices ++ [X.site c] = vs
        have hhead := T.start
        have hchain := T.chain
        rw [he] at hhead hchain
        cases vs with
        | nil => simp at hhead
        | cons x xs =>
          simp only [List.head?_cons,Option.some.injEq] at hhead
          subst x
          have htail := (edgeRun_iff G (X.site b) xs _).mpr hchain
          have hfirst := (edgeRun_iff G (X.site a) (p.interior ++ [X.site b]) _).mpr hp.2
          have hr := edgeRun_append (X.site a) (X.site b) p.interior xs p.weights T.weights hfirst htail
          have hs : ((X.site a :: p.interior) ++ T.prefixVertices) ++ [X.site c] =
              X.site a :: (p.interior ++ X.site b :: xs) := by
            simpa only [List.cons_append, List.append_assoc] using
              congrArg (fun tl => X.site a :: (p.interior ++ tl)) he
          rw [hs]
          exact (edgeRun_iff G _ _ _).mp hr
      · intro v
        simp only [List.mem_append, List.mem_cons, T.prefix_mem, hpm]
        constructor
        · rintro ((ha | hv) | hs | ht)
          · exact Or.inl ⟨a,Or.inl rfl,ha.symm⟩
          · exact Or.inr ⟨i,Or.inl rfl,hv⟩
          · obtain ⟨s,hs,he⟩ := hs
            exact Or.inl ⟨s,Or.inr hs,he⟩
          · obtain ⟨j,hj,hv⟩ := ht
            exact Or.inr ⟨j,Or.inr hj,hv⟩
        · rintro (⟨s,hs,e⟩ | ⟨j,hj,e⟩)
          · rcases hs with rfl | hs
            · exact Or.inl (Or.inl e.symm)
            · exact Or.inr (Or.inl ⟨s,hs,e⟩)
          · rcases hj with rfl | hj
            · exact Or.inl (Or.inr e)
            · exact Or.inr (Or.inr ⟨j,hj,e⟩)
      · simp [List.sum_append, hsum, T.weight_sum]
      · simp [List.length_append, hcount, T.weight_count]
    refine ⟨a :: S,congrArg (List.cons a) hS,?_⟩
    intro hsn hln
    obtain ⟨hsa,hsn⟩ := List.nodup_cons.mp hsn
    obtain ⟨hli,hln⟩ := List.nodup_cons.mp hln
    obtain ⟨T,hT⟩ := hW hsn hln
    refine ⟨prepend T, List.nodup_append'.mpr ⟨piece_dropLast_nodup hp,hT,?_⟩⟩
    intro v hv hv'
    rcases (T.prefix_mem v).mp hv' with ⟨s,hs,hvs⟩ | ⟨j,hj,hvj⟩
    · rcases List.mem_cons.mp hv with he | hvi
      · exact hsa ((X.site_inj (hvs.trans he)) ▸ hs)
      · exact X.avoids_sites i s (hvs ▸ (hpm v).mp hvi)
    · rcases List.mem_cons.mp hv with he | hvi
      · exact X.avoids_sites j a (he ▸ hvj)
      · have hne : i ≠ j := fun e => hli (e.symm ▸ hj)
        exact X.disjoint_interiors i j hne ((hpm v).mp hvi) hvj

end ZhanLongest
