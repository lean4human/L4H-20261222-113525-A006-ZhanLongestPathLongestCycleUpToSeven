import SegmentData
import OrderExchange

open SimpleGraph

namespace ZhanLongest

private theorem SegmentedRound.firsts_length {V : Type} [DecidableEq V]
    {R : V → V → ℤ → Prop} {S : Finset V} (E : SegmentedRound R (↑S : Set V)) :
    E.firsts.length = S.card := by
  rw [← List.toFinset_card_of_nodup E.firsts_nodup]
  congr 1
  ext z
  simpa using E.firsts_mem z

private theorem SegmentedRound.segments_length {V : Type} [DecidableEq V]
    {R : V → V → ℤ → Prop} {S : Finset V} (E : SegmentedRound R (↑S : Set V)) :
    E.segments.length = S.card := by
  have h := E.firsts_length
  rw [E.firsts_eq,List.length_map] at h
  exact h

noncomputable def SegmentedRound.siteEquiv {V : Type} [DecidableEq V]
    {R : V → V → ℤ → Prop} {S : Finset V} (E : SegmentedRound R (↑S : Set V)) :
    Fin S.card ≃ (↑S : Set V) :=
  Equiv.ofBijective (fun i => ⟨E.firsts[i.val]'(by rw [E.firsts_length]; exact i.isLt),
    (E.firsts_mem _).mp (List.getElem_mem _)⟩) (by
      constructor
      · intro i j he
        apply Fin.ext
        exact E.firsts_nodup.eq_of_getElem_eq (by rw [E.firsts_length]; exact i.isLt)
          (by rw [E.firsts_length]; exact j.isLt) (congrArg Subtype.val he)
      · intro z
        obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ((E.firsts_mem z.val).mpr z.property)
        refine ⟨⟨i,by rw [← E.firsts_length]; exact hi⟩,Subtype.ext he⟩)

theorem SegmentedRound.siteEquiv_val {V : Type} [DecidableEq V]
    {R : V → V → ℤ → Prop} {S : Finset V} (E : SegmentedRound R (↑S : Set V))
    (i : Fin S.card) :
    (E.siteEquiv i).val = E.firsts[i.val]'(by rw [E.firsts_length]; exact i.isLt) := rfl

theorem SegmentedRound.getEnds {V : Type} [DecidableEq V] {R : V → V → ℤ → Prop}
    {S : Finset V} (E : SegmentedRound R (↑S : Set V)) (ht : 2 ≤ S.card)
    (i : Fin S.card) :
    (E.segments[i.val]'(by rw [E.segments_length]; exact i.isLt)).first = (E.siteEquiv i).val ∧
    (E.segments[i.val]'(by rw [E.segments_length]; exact i.isLt)).last =
      (E.siteEquiv (i + ⟨1,by omega⟩)).val := by
  have hlen := E.firsts_length
  have hslen := E.segments_length
  have hi : i.val < E.segments.length := by omega
  have hi' : i.val < (E.firsts.zip (E.firsts.rotate 1)).length := by simp; omega
  have he := congrArg (fun l : List (V × V) => l[i.val]?) E.endpoints
  rw [List.getElem?_eq_getElem (by simpa using hi),List.getElem?_eq_getElem hi',
    List.getElem_map,List.getElem_zip,List.getElem_rotate,Option.some.injEq,Prod.mk.injEq] at he
  refine ⟨he.1,?_⟩
  rw [SegmentedRound.siteEquiv_val]
  convert he.2 using 1
  simp [Fin.val_add,hlen]

theorem canonicalEnds_left {t : ℕ} (ht : 2 ≤ t) (blue : List (Fin t)) (i : Fin t) :
    canonicalEnds blue (Fin.castLE (by omega : t ≤ 2*t) i) =
      unorderedEnds i (i + ⟨1,by omega⟩) := by
  have hr : (endPairs true (List.finRange t)).length = t := by simp [endPairs]
  unfold canonicalEnds
  rw [List.getElem?_append_left (by rw [hr]; exact i.isLt),List.getElem?_eq_getElem (by rw [hr]; exact i.isLt)]
  simp only [Option.getD_some,endPairs,ite_true,List.getElem_map,List.getElem_zip,
    List.getElem_finRange,List.getElem_rotate,List.length_finRange]
  rfl

theorem canonicalEnds_right {t : ℕ} (ht : 2 ≤ t) (σ : Equiv.Perm (Fin t)) (i : Fin t) :
    canonicalEnds (List.ofFn σ) (Fin.cast (by omega : t+t = 2*t) (Fin.natAdd t i)) =
      unorderedEnds (σ i) (σ (i + ⟨1,by omega⟩)) := by
  have hr : (endPairs true (List.finRange t)).length = t := by simp [endPairs]
  have hb : (endPairs true (List.ofFn σ)).length = t := by simp [endPairs]
  unfold canonicalEnds
  rw [List.getElem?_append_right (by simp [hr]),hr]
  simp only [Fin.val_cast,Fin.val_natAdd,Nat.add_sub_cancel_left]
  rw [List.getElem?_eq_getElem (by omega)]
  simp only [Option.getD_some,endPairs,ite_true,List.getElem_map,List.getElem_zip,
    List.getElem_ofFn,List.getElem_rotate,List.length_ofFn]
  congr 2

private theorem track_weight_sum_of_list {V : Type} {t : ℕ} {L : List (TrackSegment V)}
    (hL : L.length = 2*t) (piece : Fin (2*t) → ExchangePiece V)
    (hpiece : ∀ i, (piece i).weights.sum = (L[i.val]'(by rw [hL]; exact i.isLt)).piece.weights.sum) :
    trackWeight (fun i => (piece i).weights.sum) (List.finRange (2*t)) =
      (L.map fun p => p.piece.weights.sum).sum := by
  unfold trackWeight
  congr 1
  apply List.ext_getElem
  · simp [hL]
  · intro i h₁ h₂
    simpa using hpiece ⟨i,by simpa using h₁⟩

theorem build_geometry_from_rounds {V : Type} [DecidableEq V] {R : V → V → ℤ → Prop}
    {S : Finset V} (red blue : SegmentedRound R (↑S : Set V))
    (hsymm : ∀ a b w, R a b w → R b a w) (ht : 2 ≤ S.card)
    (hdis : ∀ p ∈ red.segments, ∀ q ∈ blue.segments, p.piece.interior.Disjoint q.piece.interior) :
    ∃ σ : Equiv.Perm (Fin S.card), ∃ X : TrackGeometry R (canonicalEnds (List.ofFn σ)),
      Set.range X.site = (↑S : Set V) ∧
      trackWeight (fun i => (X.piece i).weights.sum) (List.finRange (2*S.card)) =
        (red.segments.map fun p => p.piece.weights.sum).sum +
        (blue.segments.map fun p => p.piece.weights.sum).sum := by
  classical
  let t := S.card
  let σ : Equiv.Perm (Fin t) := blue.siteEquiv.trans red.siteEquiv.symm
  let site (i : Fin t) : V := (red.siteEquiv i).val
  have hsite : Function.Injective site := fun _ _ h => red.siteEquiv.injective (Subtype.ext h)
  have hrlen : red.segments.length = t := red.segments_length
  have hblen : blue.segments.length = t := blue.segments_length
  let L := red.segments ++ blue.segments
  have hLlen : L.length = 2*t := by simp [L,hrlen,hblen]; omega
  let get (i : Fin (2*t)) : TrackSegment V := L[i.val]'(by rw [hLlen]; exact i.isLt)
  let ends := canonicalEnds (List.ofFn σ)
  have hsRange : Set.range site = (↑S : Set V) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact (red.siteEquiv i).property
    · intro hz
      exact ⟨red.siteEquiv.symm ⟨z,hz⟩,congrArg Subtype.val (red.siteEquiv.apply_symm_apply ⟨z,hz⟩)⟩
  have horient : ∀ i, (get i).first = site (ends i).1 ∧ (get i).last = site (ends i).2 ∨
      (get i).first = site (ends i).2 ∧ (get i).last = site (ends i).1 := by
    intro i
    by_cases hi : i.val < t
    · let j : Fin t := ⟨i.val,hi⟩
      have hj : i = Fin.castLE (by omega : t ≤ 2*t) j := rfl
      have he : get i = red.segments[j.val]'(by omega) := by
        simp only [get,L,List.getElem_append_left (by omega : i.val < red.segments.length),j]
      have hp := red.getEnds ht j
      have hends : ends i = unorderedEnds j (j + ⟨1,by omega⟩) := by
        change canonicalEnds (List.ofFn σ) i = _
        exact (congrArg (canonicalEnds (List.ofFn σ)) hj).trans (canonicalEnds_left ht _ j)
      rw [he,hends,hp.1,hp.2]
      by_cases h : j ≤ j + ⟨1,by omega⟩
      · left
        simp [unorderedEnds,min_eq_left h,max_eq_right h,site]
      · right
        have hb : j + ⟨1,by omega⟩ ≤ j := le_of_not_ge h
        simp [unorderedEnds,min_eq_right hb,max_eq_left hb,site]
    · let j : Fin t := ⟨i.val-t,by have := i.isLt; omega⟩
      have hj : i = Fin.cast (by omega : t+t = 2*t) (Fin.natAdd t j) := by
        apply Fin.ext
        simp [j]
        omega
      have he : get i = blue.segments[j.val]'(by have := j.isLt; omega) := by
        simp only [get,L,List.getElem_append_right (by omega : red.segments.length ≤ i.val),hrlen,j]
      have hp := blue.getEnds ht j
      have hb (k : Fin t) : (blue.siteEquiv k).val = site (σ k) := by simp [site,σ]
      have hends : ends i = unorderedEnds (σ j) (σ (j + ⟨1,by omega⟩)) := by
        change canonicalEnds (List.ofFn σ) i = _
        exact (congrArg (canonicalEnds (List.ofFn σ)) hj).trans (canonicalEnds_right ht σ j)
      rw [he,hends,hp.1,hp.2,hb,hb]
      by_cases h : σ j ≤ σ (j + ⟨1,by omega⟩)
      · left
        simp [unorderedEnds,min_eq_left h,max_eq_right h]
      · right
        have hb : σ (j + ⟨1,by omega⟩) ≤ σ j := le_of_not_ge h
        simp [unorderedEnds,min_eq_right hb,max_eq_left hb]
  let forward (i : Fin (2*t)) := (get i).first = site (ends i).1
  let piece (i : Fin (2*t)) : ExchangePiece V :=
    if forward i then (get i).piece else ⟨(get i).piece.interior.reverse,(get i).piece.weights.reverse⟩
  have hpMem (i : Fin (2*t)) : get i ∈ red.segments ∨ get i ∈ blue.segments :=
    List.mem_append.mp (List.getElem_mem _)
  have hp (i : Fin (2*t)) : exchangePath R (get i).first (get i).last (get i).piece :=
    (hpMem i).elim (red.paths _) (blue.paths _)
  have hpint (i : Fin (2*t)) (z : V) : z ∈ (piece i).interior ↔ z ∈ (get i).piece.interior := by
    by_cases h : forward i <;> simp [piece,h]
  have hweight (i : Fin (2*t)) : (piece i).weights.sum = (get i).piece.weights.sum := by
    by_cases h : forward i <;> simp [piece,h]
  let X : TrackGeometry R ends := {
    site := site
    site_inj := hsite
    piece := piece
    path := by
      intro i
      by_cases h : forward i
      · have hlast : (get i).last = site (ends i).2 := by
          rcases horient i with hh | hh
          · exact hh.2
          · have he : site (ends i).1 = site (ends i).2 := h.symm.trans hh.1
            exact hh.2.trans he
        simpa [piece,h,show (get i).first = site (ends i).1 from h,hlast] using hp i
      · obtain ⟨h₁,h₂⟩ := (horient i).resolve_left (fun he => h he.1)
        simpa [piece,h,h₁,h₂] using reverse_piece_path hsymm _ _ _ (hp i)
    avoids_sites := by
      intro i s hz
      have hmem := (hpint i (site s)).mp hz
      have hn : site s ∉ (↑S : Set V) := (hpMem i).elim
        (fun hi => red.interior_out _ hi _ hmem) (fun hi => blue.interior_out _ hi _ hmem)
      exact hn (red.siteEquiv s).property
    disjoint_interiors := by
      intro i j hij z hi hj
      have hi' := (hpint i z).mp hi
      have hj' := (hpint j z).mp hj
      have hnR : red.segments.Nodup := List.Nodup.of_map _ (red.firsts_eq ▸ red.firsts_nodup)
      have hnB : blue.segments.Nodup := List.Nodup.of_map _ (blue.firsts_eq ▸ blue.firsts_nodup)
      by_cases hiL : i.val < t <;> by_cases hjL : j.val < t
      · have ei : get i = red.segments[i.val]'(by omega) := by simp [get,L,List.getElem_append_left (by omega : i.val < red.segments.length)]
        have ej : get j = red.segments[j.val]'(by omega) := by simp [get,L,List.getElem_append_left (by omega : j.val < red.segments.length)]
        rw [ei] at hi'
        rw [ej] at hj'
        exact red.interior_disjoint _ (List.getElem_mem _) _ (List.getElem_mem _)
          (fun h => hij (Fin.ext (hnR.eq_of_getElem_eq _ _ h))) hi' hj'
      · have ei : get i = red.segments[i.val]'(by omega) := by simp [get,L,List.getElem_append_left (by omega : i.val < red.segments.length)]
        have ej : get j = blue.segments[j.val-t]'(by have := j.isLt; omega) := by simp [get,L,List.getElem_append_right (by omega : red.segments.length ≤ j.val),hrlen]
        rw [ei] at hi'
        rw [ej] at hj'
        exact hdis _ (List.getElem_mem _) _ (List.getElem_mem _) hi' hj'
      · have ei : get i = blue.segments[i.val-t]'(by have := i.isLt; omega) := by simp [get,L,List.getElem_append_right (by omega : red.segments.length ≤ i.val),hrlen]
        have ej : get j = red.segments[j.val]'(by omega) := by simp [get,L,List.getElem_append_left (by omega : j.val < red.segments.length)]
        rw [ei] at hi'
        rw [ej] at hj'
        exact hdis _ (List.getElem_mem _) _ (List.getElem_mem _) hj' hi'
      · have ei : get i = blue.segments[i.val-t]'(by have := i.isLt; omega) := by simp [get,L,List.getElem_append_right (by omega : red.segments.length ≤ i.val),hrlen]
        have ej : get j = blue.segments[j.val-t]'(by have := j.isLt; omega) := by simp [get,L,List.getElem_append_right (by omega : red.segments.length ≤ j.val),hrlen]
        rw [ei] at hi'
        rw [ej] at hj'
        exact blue.interior_disjoint _ (List.getElem_mem _) _ (List.getElem_mem _)
          (fun h => hij (Fin.ext (by have := hnB.eq_of_getElem_eq _ _ h; omega))) hi' hj'
  }
  refine ⟨σ,X,hsRange,?_⟩
  change trackWeight (fun i => (piece i).weights.sum) (List.finRange (2*t)) = _
  rw [track_weight_sum_of_list hLlen piece hweight]
  simp [L,List.sum_append]

end ZhanLongest
