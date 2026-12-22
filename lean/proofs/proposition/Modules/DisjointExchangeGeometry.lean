import CommonExchangeGeometry
import ExchangeWeights

namespace ZhanLongest

theorem endPairs_open_cons {t : ℕ} (a b : Fin t) (l : List (Fin t)) :
    endPairs false (a :: b :: l) = unorderedEnds a b :: endPairs false (b :: l) := rfl

theorem mem_endPairs_open {t : ℕ} {l : List (Fin t)} {p : Fin t × Fin t}
    (hp : p ∈ endPairs false l) : p.1 ∈ l ∧ p.2 ∈ l := by
  induction l with
  | nil => simp [endPairs] at hp
  | cons a l ih =>
    cases l with
    | nil => simp [endPairs] at hp
    | cons b l =>
      rw [endPairs_open_cons,List.mem_cons] at hp
      rcases hp with rfl | hp
      · by_cases h : a ≤ b
        · simp [unorderedEnds,min_eq_left h,max_eq_right h]
        · have h' : b ≤ a := le_of_not_ge h
          simp [unorderedEnds,min_eq_right h',max_eq_left h']
      · exact (ih hp).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

theorem nodup_endPairs_open {t : ℕ} {l : List (Fin t)} (hl : l.Nodup) :
    (endPairs false l).Nodup := by
  induction l with
  | nil => simp [endPairs]
  | cons a l ih =>
    cases l with
    | nil => simp [endPairs]
    | cons b l =>
      rw [endPairs_open_cons,List.nodup_cons]
      refine ⟨?_,ih (List.nodup_cons.mp hl).2⟩
      intro hp
      have hm := mem_endPairs_open hp
      apply (List.nodup_cons.mp hl).1
      by_cases h : a ≤ b
      · simpa [unorderedEnds,min_eq_left h] using hm.1
      · have h' : b ≤ a := le_of_not_ge h
        simpa [unorderedEnds,max_eq_left h'] using hm.2

theorem choose_tracks {t : ℕ} {ends : Fin (2*t) → Fin t × Fin t}
    {ok : Fin (2*t) → Prop} (pairs : List (Fin t × Fin t))
    (h : ∀ p ∈ pairs, ∃ i, ends i = p ∧ ok i) :
    ∃ labels : List (Fin (2*t)), labels.map ends = pairs ∧ ∀ i ∈ labels, ok i := by
  induction pairs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons p pairs ih =>
    obtain ⟨i,hi,hio⟩ := h p (by simp)
    obtain ⟨labels,hl,ho⟩ := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    refine ⟨i :: labels, by simp [hi,hl],?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hio
    · exact ho j hj

theorem expand_site_path {V : Type} {t : ℕ} {G : V → V → ℤ → Prop}
    {ends : Fin (2*t) → Fin t × Fin t}
    (X : TrackGeometry G ends) (hsymm : ∀ a b w, G a b w → G b a w)
    {a b : Fin t} {sites : List (Fin t)} (hsite : sites.Nodup)
    (hhead : sites.head? = some a) (hlast : sites.getLast? = some b) (hne : a ≠ b)
    {labels : List (Fin (2*t))} (hl : labels.map ends = endPairs false sites) :
    ∃ p : ExchangePiece V, exchangePath G (X.site a) (X.site b) p ∧
      p.weights.sum = trackWeight (fun i => (X.piece i).weights.sum) labels ∧
      InteriorSupported X labels p := by
  have hn : sites ≠ [] := fun he => by simp [he] at hhead
  obtain ⟨z,rest,rfl⟩ := List.exists_cons_of_ne_nil hn
  have hz : z = a := by simpa using hhead
  subst z
  obtain ⟨v,R,hv⟩ := SiteRoute.exists_from_pairs a rest labels hl
  have hvb : v = b := Option.some.inj (hv.symm.trans hlast)
  subst v
  obtain ⟨S,hS,hex⟩ := R.expand X hsymm
  have hSN : (S ++ [b]).Nodup := hS ▸ hsite
  have hln : labels.Nodup := List.Nodup.of_map ends (hl ▸ nodup_endPairs_open hsite)
  obtain ⟨W,hW⟩ := hex (List.nodup_append'.mp hSN).1 hln
  have hlast_not : X.site b ∉ W.prefixVertices := by
    intro h
    rcases (W.prefix_mem _).mp h with ⟨s,hs,he⟩ | ⟨i,_,hi⟩
    · have he' := X.site_inj he
      subst s
      exact (List.nodup_append'.mp hSN).2.2 hs (by simp)
    · exact X.avoids_sites i b hi
  have hprefix : W.prefixVertices ≠ [] := by
    intro he
    have h := W.start
    rw [he] at h
    exact hne (X.site_inj (Option.some.inj h)).symm
  obtain ⟨z,inner,hp⟩ := List.exists_cons_of_ne_nil hprefix
  have hz : z = X.site a := by simpa [hp] using W.start
  subst z
  refine ⟨⟨inner,W.weights⟩,⟨?_,?_⟩,W.weight_sum,?_⟩
  · have hn : (W.prefixVertices ++ [X.site b]).Nodup :=
      List.nodup_append'.mpr ⟨hW,by simp,fun z hz hs => by
        have he : z = X.site b := by simpa using hs
        exact hlast_not (he ▸ hz)⟩
    simpa [exchangeVertices,hp] using hn
  · simpa [exchangeVertices,hp] using W.chain
  · intro z hz
    have hm : z ∈ W.prefixVertices := by rw [hp]; exact List.mem_cons_of_mem _ hz
    rcases (W.prefix_mem z).mp hm with ⟨s,_,hs⟩ | h
    · exact Or.inl ⟨s,hs⟩
    · exact Or.inr h

theorem expand_joining_path {V : Type} {t : ℕ} {G : V → V → ℤ → Prop}
    {ends : Fin (2*t) → Fin t × Fin t}
    (X : TrackGeometry G ends) (hsymm : ∀ a b w, G a b w → G b a w)
    {a b : Fin t} {sites : List (Fin t)} (hsite : sites.Nodup)
    (hj : joins a b sites) (hne : a ≠ b)
    {labels : List (Fin (2*t))} (hl : labels.map ends = endPairs false sites) :
    ∃ p : ExchangePiece V, exchangePath G (X.site a) (X.site b) p ∧
      p.weights.sum = trackWeight (fun i => (X.piece i).weights.sum) labels ∧
      InteriorSupported X labels p := by
  rcases hj with ⟨hh,ht⟩ | ⟨hh,ht⟩
  · exact expand_site_path X hsymm hsite hh ht hne hl
  · obtain ⟨p,hp,hw,hi⟩ := expand_site_path X hsymm hsite hh ht hne.symm hl
    refine ⟨⟨p.interior.reverse,p.weights.reverse⟩,reverse_piece_path hsymm _ _ p hp,?_,?_⟩
    · simpa using hw
    · intro z hz
      exact hi z (List.mem_reverse.mp hz)

end ZhanLongest
