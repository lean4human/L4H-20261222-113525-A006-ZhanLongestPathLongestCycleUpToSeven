import TrackCoverage
import TrackWeights

open SimpleGraph

namespace ZhanLongest

def OrderCertificate.partition {t g : ℕ} (C : OrderCertificate t g) :
    TrackPartition (Fin (2*t)) (Fin g) :=
  ⟨C.groups, C.sides⟩

def InteriorClear {V I : Type} {G : SimpleGraph V} {track : I → Set V}
    {opp : I → I → Prop} {sites : Set V} (q : OppositeConnector G track opp sites) (i : I) :
    Prop := ∀ z ∈ q.walk.support, z ≠ q.x → z ≠ q.y → z ∉ track i

theorem selected_contains_iff {t g : ℕ} (C : OrderCertificate t g)
    (pick : Fin g → Bool) (i : Fin (2*t)) :
    i ∈ C.selected pick ↔ C.sides i = pick (C.groups i) := by
  simp [OrderCertificate.selected]

theorem opposite_connector_tours {t g : ℕ} (C : OrderCertificate t g) (hv : C.ToursValid)
    {V : Type} {G : SimpleGraph V} {track : Fin (2*t) → Set V} {sites : Set V}
    (q : OppositeConnector G track C.partition.opposite sites)
    (hm : ∀ p : OppositeConnector G track C.partition.opposite sites, q.walk.length ≤ p.walk.length)
    {weight : Fin (2*t) → ℤ} {c : ℤ}
    (hweight : trackWeight weight (List.finRange (2*t)) = 2*c)
    (hmax : ∀ T : TourCertificate t, T.Valid C.ends → trackWeight weight T.tracks ≤ c) :
    ∃ U W : TourCertificate t,
      U.Valid C.ends ∧ W.Valid C.ends ∧
      trackWeight weight U.tracks = c ∧ trackWeight weight W.tracks = c ∧
      q.i ∈ U.tracks ∧ q.j ∉ U.tracks ∧ q.j ∈ W.tracks ∧ q.i ∉ W.tracks ∧
      (∀ i ∈ U.tracks, InteriorClear q i) ∧ (∀ i ∈ W.tracks, InteriorClear q i) := by
  classical
  have hj : C.groups q.i = C.groups q.j := q.relation.1
  have hne : C.sides q.i ≠ C.sides q.j := q.relation.2
  have hc (j : Fin g) := TrackPartition.connector_clear_side q hm j
  choose clear hclear using hc
  let first (j : Fin g) := if j = C.groups q.i then C.sides q.i else clear j
  let last (j : Fin g) := if j = C.groups q.i then C.sides q.j else clear j
  obtain ⟨U,hUm,hU⟩ := hv.2 first
  obtain ⟨W,hWm,hW⟩ := hv.2 last
  have hU' (i) : i ∈ U.tracks ↔ C.sides i = first (C.groups i) :=
    (hU.mem_iff).trans (selected_contains_iff C first i)
  have hW' (i) : i ∈ W.tracks ↔ C.sides i = last (C.groups i) :=
    (hW.mem_iff).trans (selected_contains_iff C last i)
  have hUi : q.i ∈ U.tracks := (hU' q.i).mpr (by simp [first])
  have hUj : q.j ∉ U.tracks := by
    rw [hU',← hj]
    simpa [first] using hne.symm
  have hWj : q.j ∈ W.tracks := (hW' q.j).mpr (by simp [last,← hj])
  have hWi : q.i ∉ W.tracks := by
    rw [hW']
    simpa [last] using hne
  have hclear_group (i) (hi : C.groups i = C.groups q.i) : InteriorClear q i := by
    intro z hz hx hy
    exact TrackPartition.connector_has_clear_group q hm hz hx hy hi
  refine ⟨U,W,hv.1 U hUm,hv.1 W hWm,?_,?_,hUi,hUj,hWj,hWi,?_,?_⟩
  · rw [trackWeight_perm weight hU]
    exact selected_weight C hv hweight hmax first
  · rw [trackWeight_perm weight hW]
    exact selected_weight C hv hweight hmax last
  · intro i hi
    by_cases he : C.groups i = C.groups q.i
    · exact hclear_group i he
    · exact hclear (C.groups i) i rfl (by simpa [OrderCertificate.partition,first,he] using (hU' i).mp hi)
  · intro i hi
    by_cases he : C.groups i = C.groups q.i
    · exact hclear_group i he
    · exact hclear (C.groups i) i rfl (by simpa [OrderCertificate.partition,last,he] using (hW' i).mp hi)

theorem ordinary_clean_track {t g : ℕ} (C : OrderCertificate t g)
    {V : Type} {G : SimpleGraph V} {track : Fin (2*t) → Set V} {sites : Set V}
    (q : OppositeConnector G track C.partition.opposite sites)
    (hm : ∀ p : OppositeConnector G track C.partition.opposite sites, q.walk.length ≤ p.walk.length)
    {a : Fin t × Fin t} (ha : C.hasCleanCopy q.i q.j a) :
    ∃ k, k ≠ q.i ∧ k ≠ q.j ∧ C.ends k = a ∧ InteriorClear q k := by
  have clean_group (k) (hk : C.groups k = C.groups q.i) : InteriorClear q k :=
    fun z hz hx hy => TrackPartition.connector_has_clear_group q hm hz hx hy hk
  rcases ha with ⟨k,hki,hkj,he,hg⟩ | ⟨k,l,hki,hkj,hli,hlj,hp⟩
  · exact ⟨k,hki,hkj,he,clean_group k hg⟩
  · obtain ⟨hka,hla,hop,_⟩ := hp
    obtain ⟨b,hb⟩ := TrackPartition.connector_clear_side q hm (C.groups k)
    by_cases hs : C.sides k = b
    · exact ⟨k,hki,hkj,hka,hb k rfl hs⟩
    · have hls : C.sides l = b := by
        exact (show ∀ x y b : Bool, x ≠ y → x ≠ b → y = b from by decide)
          (C.sides k) (C.sides l) b hop.2 hs
      exact ⟨l,hli,hlj,hla,hb l hop.1.symm hls⟩

theorem three_way_split {V I : Type} [DecidableEq I] {G : SimpleGraph V}
    {track : I → Set V} {sites : Set V} {family : Set I}
    (q : OppositeConnector G track (fun i j => i ∈ family ∧ j ∉ family) sites)
    (hm : ∀ p : OppositeConnector G track (fun i j => i ∈ family ∧ j ∉ family) sites,
      q.walk.length ≤ p.walk.length) :
    ∀ i, InteriorClear q i := by
  intro i z hz hx hy hi
  by_cases hf : i ∈ family
  · exact opposite_connector_no_internal_opposite_left q hm hz hx hi ⟨hf,q.relation.2⟩
  · exact opposite_connector_no_internal_opposite_right q hm hz hy hi ⟨q.relation.1,hf⟩

end ZhanLongest
