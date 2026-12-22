import TourExpansion
import PieceSplicing

namespace ZhanLongest

theorem SiteRoute.append {t : ℕ} {ends : Fin (2*t) → Fin t × Fin t}
    {a b c : Fin t} {first second : List (Fin t)} {A B : List (Fin (2*t))}
    (P : SiteRoute ends a first b A) (Q : SiteRoute ends b second c B) :
    SiteRoute ends a (first ++ second) c (A ++ B) := by
  induction P with
  | nil => exact Q
  | cons i he P ih => exact .cons i he (ih Q)

theorem SiteRoute.cut_label {t : ℕ} {ends : Fin (2*t) → Fin t × Fin t}
    {a b : Fin t} {rest : List (Fin t)} {labels : List (Fin (2*t))}
    (R : SiteRoute ends a rest b labels) (i : Fin (2*t)) (hi : i ∈ labels) :
    ∃ u v first second A B,
      SiteRoute ends a first u A ∧ unorderedEnds u v = ends i ∧
      SiteRoute ends v second b B ∧
      rest = first ++ v :: second ∧ labels = A ++ i :: B := by
  induction R with
  | nil => simp at hi
  | @cons a s b rest labels j he R ih =>
    rcases List.mem_cons.mp hi with h | h
    · subst j
      exact ⟨a,s,[],rest,[],labels,.nil a,he,R,rfl,rfl⟩
    · obtain ⟨u,v,first,second,A,B,hA,huv,hB,hrest,hl⟩ := ih h
      exact ⟨u,v,s::first,second,j::A,B,.cons j he hA,huv,hB,
        congrArg (List.cons s) hrest,congrArg (List.cons j) hl⟩

theorem TourCertificate.cut {V : Type} {t : ℕ} {G : V → V → ℤ → Prop}
    {ends : Fin (2*t) → Fin t × Fin t} (X : TrackGeometry G ends)
    (hsymm : ∀ a b w, G a b w → G b a w)
    (T : TourCertificate t) (hT : T.Valid ends)
    (i : Fin (2*t)) (hi : i ∈ T.tracks) :
    ∃ (u v : Fin t) (p : ExchangePiece V),
      unorderedEnds u v = ends i ∧ exchangePath G (X.site v) (X.site u) p ∧
      p.weights.sum + (X.piece i).weights.sum = trackWeight (fun j => (X.piece j).weights.sum) T.tracks ∧
      (∀ z ∈ p.interior, (∃ s, X.site s = z) ∨
        (∃ j ∈ T.tracks, j ≠ i ∧ z ∈ (X.piece j).interior)) := by
  obtain ⟨a,rest,hSite⟩ : ∃ a rest, T.sites = a :: rest := by
    cases he : T.sites with
    | nil =>
      have hnil := hT.2.2
      rw [he] at hnil
      simp [endPairs] at hnil
      simp [hnil] at hi
    | cons a rest => exact ⟨a,rest,rfl⟩
  have hpairs : T.tracks.map ends = endPairs false (a :: (rest ++ [a])) := by
    rw [hT.2.2,hSite,endPairs_close]
    rfl
  obtain ⟨b,R,hb⟩ := SiteRoute.exists_from_pairs a (rest ++ [a]) T.tracks hpairs
  have hba : b = a := by
    change ((a :: rest) ++ [a]).getLast? = some b at hb
    rw [List.getLast?_concat,Option.some.injEq] at hb
    exact hb.symm
  subst b
  obtain ⟨u,v,first,second,A,B,hA,huv,hB,hr,hl⟩ := R.cut_label i hi
  have hroute := hB.append hA
  have hNodup : T.sites.Nodup := hT.1.nodup_iff.mpr (List.nodup_finRange _)
  obtain ⟨prefixA,hprefixA⟩ := hA.append_sites
  obtain ⟨prefixB,hprefixB⟩ := hB.append_sites
  have hfull : T.sites ++ [a] = (prefixA ++ [u]) ++ (prefixB ++ [a]) := by
    rw [← hprefixA,← hprefixB,hSite]
    simpa only [List.cons_append,List.append_assoc] using congrArg (List.cons a) hr
  have hTsite : T.sites = prefixA ++ u :: prefixB := by
    apply List.append_cancel_right (bs := [a])
    rw [hfull]
    simp [List.append_assoc]
  have hFullRoute : v :: (second ++ first) = prefixB ++ (prefixA ++ [u]) := by
    have hb : (v :: second) ++ first = prefixB ++ (a :: first) := by
      rw [hprefixB,List.append_assoc,List.singleton_append]
    simpa only [List.cons_append,hprefixA] using hb
  have hpN : (prefixB ++ prefixA ++ [u]).Nodup := by
    have hperm : (prefixB ++ prefixA ++ [u]).Perm T.sites := by
      rw [hTsite]
      simpa only [List.append_assoc,List.singleton_append] using
        (List.perm_append_comm (l₁ := prefixB) (l₂ := prefixA ++ [u]))
    exact hperm.nodup_iff.mpr hNodup
  have hlN : (B ++ A).Nodup := by
    have htN := hT.2.1
    rw [hl,List.nodup_append',List.nodup_cons] at htN
    exact List.nodup_append'.mpr ⟨htN.2.1.2,htN.1,
      fun j hjB hjA => htN.2.2 hjA (List.mem_cons.mpr (Or.inr hjB))⟩
  obtain ⟨S,hS,hW⟩ := hroute.expand X hsymm
  have hSP : S = prefixB ++ prefixA := by
    apply List.append_cancel_right (bs := [u])
    rw [← hS,hFullRoute,List.append_assoc]
  have hsn : S.Nodup := by
    rw [hSP]
    exact (List.nodup_append'.mp hpN).1
  obtain ⟨W,hWn⟩ := hW hsn hlN
  have hu_not : X.site u ∉ W.prefixVertices := by
    intro hz
    rcases (W.prefix_mem _).mp hz with ⟨s,hs,he⟩ | ⟨j,hj,he⟩
    · have hs' := X.site_inj he
      rw [hs',hSP] at hs
      exact (List.nodup_append'.mp hpN).2.2 hs (by simp)
    · exact X.avoids_sites j u he
  have hnodup : (W.prefixVertices ++ [X.site u]).Nodup :=
    List.nodup_append'.mpr ⟨hWn,by simp,fun z hz hz' => by
      have he : z = X.site u := by simpa using hz'
      exact hu_not (he ▸ hz)⟩
  have hne : (ends i).1 ≠ (ends i).2 := by
    intro h
    exact (List.nodup_cons.mp (X.path i).1).1 (by simp [h])
  have huv_ne : u ≠ v := by
    intro h
    subst v
    have he : (u,u) = ends i := by simpa [unorderedEnds] using huv
    exact hne ((congrArg Prod.fst he).symm.trans (congrArg Prod.snd he))
  have hprefix : W.prefixVertices ≠ [] := by
    intro he
    have h := W.start
    rw [he] at h
    have h' : X.site u = X.site v := Option.some.inj h
    exact huv_ne (X.site_inj h')
  obtain ⟨z,inner,hp⟩ := List.exists_cons_of_ne_nil hprefix
  have hz : z = X.site v := by
    have hh := W.start
    rw [hp] at hh
    simpa using hh
  subst z
  let p : ExchangePiece V := ⟨inner,W.weights⟩
  refine ⟨u,v,p,huv,⟨?_,?_⟩,?_,?_⟩
  · simpa [exchangeVertices,p,hp] using hnodup
  · simpa [exchangeVertices,p,hp] using W.chain
  · rw [show p.weights.sum = W.weights.sum from rfl, W.weight_sum,hl]
    simp [trackWeight,List.sum_append]
    omega
  · intro z hz
    have hmem : z ∈ W.prefixVertices := by rw [hp]; exact List.mem_cons.mpr (Or.inr hz)
    rcases (W.prefix_mem z).mp hmem with ⟨s,_,hs⟩ | ⟨j,hj,hz'⟩
    · exact Or.inl ⟨s,hs⟩
    · have hne : j ≠ i := by
        intro he
        subst j
        have hn := hT.2.1
        rw [hl,List.nodup_append',List.nodup_cons] at hn
        rcases List.mem_append.mp hj with hj | hj
        · exact hn.2.1.1 hj
        · exact hn.2.2 hj (by simp)
      exact Or.inr ⟨j,by
        rw [hl]
        rcases List.mem_append.mp hj with hj | hj
        · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inr hj))
        · exact List.mem_append_left _ hj, hne,hz'⟩

end ZhanLongest
