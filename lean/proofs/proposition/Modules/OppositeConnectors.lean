import Connectors

open SimpleGraph

namespace ZhanLongest

structure OppositeConnector {V I : Type} (G : SimpleGraph V) (track : I → Set V)
    (opposite : I → I → Prop) (S : Set V) where
  i : I
  j : I
  x : V
  y : V
  walk : G.Walk x y
  hx : x ∈ track i
  hy : y ∈ track j
  relation : opposite i j
  isPath : walk.IsPath
  avoids : ∀ z ∈ walk.support, z ∉ S

theorem shortest_opposite_connector {V I : Type} {G : SimpleGraph V}
    {track : I → Set V} {opposite : I → I → Prop} {S : Set V}
    (hconn : (G.induce Sᶜ).Connected)
    (hout : ∀ i, track i ⊆ Sᶜ)
    (hex : ∃ i j, opposite i j ∧ (track i).Nonempty ∧ (track j).Nonempty) :
    ∃ q : OppositeConnector G track opposite S,
      ∀ p : OppositeConnector G track opposite S, q.walk.length ≤ p.walk.length := by
  classical
  obtain ⟨i,j,hij,hi,hj⟩ := hex
  have hA : (track i \ S).Nonempty := by
    obtain ⟨x,hx⟩ := hi
    exact ⟨x,hx,hout i hx⟩
  have hB : (track j \ S).Nonempty := by
    obtain ⟨y,hy⟩ := hj
    exact ⟨y,hy,hout j hy⟩
  obtain ⟨P,hP⟩ := exists_connector_avoiding hconn hA hB
  let q : OppositeConnector G track opposite S :=
    ⟨i,j,P.first,P.last,P.walk,P.first_mem.1,P.last_mem.1,hij,P.isPath,hP⟩
  let possible (n : ℕ) := ∃ q : OppositeConnector G track opposite S, q.walk.length = n
  have hp : ∃ n, possible n := ⟨q.walk.length,q,rfl⟩
  obtain ⟨Q,hQ⟩ := Nat.find_spec hp
  refine ⟨Q,fun P => ?_⟩
  rw [hQ]
  exact Nat.find_min' hp ⟨P,rfl⟩

theorem opposite_connector_no_internal_opposite_left {V I : Type} {G : SimpleGraph V}
    {track : I → Set V} {opposite : I → I → Prop} {S : Set V}
    (q : OppositeConnector G track opposite S)
    (hmin : ∀ p : OppositeConnector G track opposite S, q.walk.length ≤ p.walk.length)
    {z : V} (hz : z ∈ q.walk.support) (hzx : z ≠ q.x) {i : I}
    (hi : z ∈ track i) (hij : opposite i q.j) : False := by
  obtain ⟨l,rfl,hl⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  have hlpos : 0 < l := by
    by_contra! hn
    have he : l=0 := by omega
    exact hzx (by simp [he])
  let p : OppositeConnector G track opposite S :=
    ⟨i,q.j,_,q.y,q.walk.drop l,hi,q.hy,hij,q.isPath.drop l,
      fun z hz => q.avoids z ((q.walk.isSubwalk_drop l).support_subset hz)⟩
  have h := hmin p
  change q.walk.length ≤ (q.walk.drop l).length at h
  rw [Walk.drop_length] at h
  omega

theorem opposite_connector_no_internal_opposite_right {V I : Type} {G : SimpleGraph V}
    {track : I → Set V} {opposite : I → I → Prop} {S : Set V}
    (q : OppositeConnector G track opposite S)
    (hmin : ∀ p : OppositeConnector G track opposite S, q.walk.length ≤ p.walk.length)
    {z : V} (hz : z ∈ q.walk.support) (hzy : z ≠ q.y) {j : I}
    (hj : z ∈ track j) (hij : opposite q.i j) : False := by
  obtain ⟨l,rfl,hl⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  have hlt : l < q.walk.length := by
    by_contra! hn
    have he : l = q.walk.length := by omega
    exact hzy (he ▸ q.walk.getVert_length)
  let p : OppositeConnector G track opposite S :=
    ⟨q.i,j,q.x,_,q.walk.take l,q.hx,hj,hij,q.isPath.take l,
      fun z hz => q.avoids z ((q.walk.isSubwalk_take l).support_subset hz)⟩
  have h := hmin p
  change q.walk.length ≤ (q.walk.take l).length at h
  rw [Walk.take_length, min_eq_left hl] at h
  omega

theorem opposite_connector_pos {V I : Type} {G : SimpleGraph V}
    {track : I → Set V} {opposite : I → I → Prop} {S : Set V}
    (q : OppositeConnector G track opposite S)
    (hdis : ∀ i j, opposite i j → Disjoint (track i) (track j)) :
    0 < q.walk.length := by
  by_contra! hh
  have he := Walk.eq_of_length_eq_zero (show q.walk.length = 0 by omega)
  exact Set.disjoint_left.mp (hdis _ _ q.relation) q.hx (he.symm ▸ q.hy)

end ZhanLongest
