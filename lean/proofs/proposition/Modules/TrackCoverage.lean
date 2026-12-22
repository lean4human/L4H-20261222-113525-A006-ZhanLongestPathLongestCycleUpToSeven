import OppositeConnectors

open SimpleGraph Finset

namespace ZhanLongest

/-- A partition into selectable pairs of sides. -/
structure TrackPartition (I J : Type) where
  group : I → J
  side : I → Bool

def TrackPartition.opposite {I J : Type} (parts : TrackPartition I J) (i j : I) : Prop :=
  parts.group i = parts.group j ∧ parts.side i ≠ parts.side j

def TrackPartition.selected {I J : Type} (parts : TrackPartition I J) (pick : J → Bool) : Set I :=
  {i | parts.side i = pick (parts.group i)}

theorem TrackPartition.cover_or_opposite {I J : Type} (parts : TrackPartition I J)
    (occupied : Set I) :
    (∃ pick : J → Bool, occupied ⊆ parts.selected pick) ∨
    ∃ i ∈ occupied, ∃ j ∈ occupied, parts.opposite i j := by
  classical
  by_cases h : ∃ i ∈ occupied, ∃ j ∈ occupied, parts.opposite i j
  · exact Or.inr h
  left
  let pick (j : J) := decide (∃ i ∈ occupied, parts.group i = j ∧ parts.side i = true)
  refine ⟨pick, ?_⟩
  intro i hi
  change parts.side i = pick (parts.group i)
  cases hs : parts.side i
  · have hnone : ¬ ∃ j ∈ occupied, parts.group j = parts.group i ∧ parts.side j = true := by
      rintro ⟨j,hj,hij,hjTrue⟩
      exact h ⟨j,hj,i,hi,hij,by simp [hjTrue,hs]⟩
    simp [pick,hnone]
  · have hex : ∃ j ∈ occupied, parts.group j = parts.group i ∧ parts.side j = true :=
      ⟨i,hi,rfl,hs⟩
    simp [pick,hex]

theorem TrackPartition.connector_has_clear_group {V I J : Type} {G : SimpleGraph V}
    {parts : TrackPartition I J} {track : I → Set V} {S : Set V}
    (q : OppositeConnector G track parts.opposite S)
    (hmin : ∀ p : OppositeConnector G track parts.opposite S, q.walk.length ≤ p.walk.length)
    {z : V} (hz : z ∈ q.walk.support) (hzx : z ≠ q.x) (hzy : z ≠ q.y)
    {i : I} (hi : parts.group i = parts.group q.i) : z ∉ track i := by
  intro hm
  by_cases hside : parts.side i = parts.side q.i
  · apply opposite_connector_no_internal_opposite_left q hmin hz hzx hm
    exact ⟨hi.trans q.relation.1,hside ▸ q.relation.2⟩
  · apply opposite_connector_no_internal_opposite_right q hmin hz hzy hm
    exact ⟨hi.symm,Ne.symm hside⟩

theorem opposite_internal_tracks_of_order {V I : Type} {G : SimpleGraph V}
    {track : I → Set V} {opposite : I → I → Prop} {S : Set V}
    (q : OppositeConnector G track opposite S)
    (hmin : ∀ p : OppositeConnector G track opposite S, q.walk.length ≤ p.walk.length)
    {r s : ℕ} {i j : I}
    (hrs : r ≤ s) (hse : s ≤ q.walk.length)
    (hshort : s-r < q.walk.length)
    (hr : q.walk.getVert r ∈ track i) (hs : q.walk.getVert s ∈ track j)
    (hop : opposite i j) : False := by
  let p := (q.walk.drop r).take (s-r)
  have he : (q.walk.drop r).getVert (s-r) = q.walk.getVert s := by
    rw [Walk.drop_getVert]
    congr 1
    omega
  let P := p.copy rfl he
  have hP : P.IsPath := by simpa [P,p,Walk.isPath_copy] using (q.isPath.drop r).take (s-r)
  have hp (z) (hz : z ∈ P.support) : z ∉ S := by
    apply q.avoids
    rw [show P.support = p.support by simp [P]]
      at hz
    exact ((q.walk.drop r).isSubwalk_take (s-r) |>.trans (q.walk.isSubwalk_drop r)).support_subset hz
  let v : OppositeConnector G track opposite S :=
    ⟨i,j,_,_,P,hr,hs,hop,hP,hp⟩
  have hle := hmin v
  change q.walk.length ≤ P.length at hle
  rw [Walk.length_copy, Walk.take_length, Walk.drop_length, min_eq_left (by omega)] at hle
  omega

theorem TrackPartition.connector_clear_side {V I J : Type} {G : SimpleGraph V}
    {parts : TrackPartition I J} {track : I → Set V} {S : Set V}
    (q : OppositeConnector G track parts.opposite S)
    (hmin : ∀ p : OppositeConnector G track parts.opposite S, q.walk.length ≤ p.walk.length)
    (g : J) :
    ∃ side : Bool, ∀ i, parts.group i = g → parts.side i = side →
      ∀ z ∈ q.walk.support, z ≠ q.x → z ≠ q.y → z ∉ track i := by
  by_contra! hb
  obtain ⟨i,hig,hit,x,hx,hxx,hxy,hxi⟩ := hb true
  obtain ⟨j,hjg,hjf,y,hy,hyx,hyy,hyj⟩ := hb false
  obtain ⟨r,hr,hrl⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  obtain ⟨s,hs,hsl⟩ := Walk.mem_support_iff_exists_getVert.mp hy
  have h₁ : 0 < r := by
    by_contra! h
    have e : r = 0 := by omega
    exact hxx (by simpa [e] using hr.symm)
  have h₂ : 0 < s := by
    by_contra! h
    have e : s = 0 := by omega
    exact hyx (by simpa [e] using hs.symm)
  have hij : parts.opposite i j := ⟨hig.trans hjg.symm,by simp [hit,hjf]⟩
  by_cases hle : r ≤ s
  · exact opposite_internal_tracks_of_order q hmin hle hsl (by omega) (hr.symm ▸ hxi)
      (hs.symm ▸ hyj) hij
  · exact opposite_internal_tracks_of_order q hmin (by omega : s ≤ r) hrl (by omega)
      (hs.symm ▸ hyj) (hr.symm ▸ hxi) ⟨hij.1.symm,hij.2.symm⟩

end ZhanLongest
