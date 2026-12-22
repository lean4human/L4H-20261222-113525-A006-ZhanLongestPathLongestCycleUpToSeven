import Target
import Mathlib

open SimpleGraph

namespace ZhanLongest

/-- A path between two vertex sets with no internal vertex in either set. -/
structure Connector {V : Type} (G : SimpleGraph V) (A B : Set V) where
  first : V
  last : V
  walk : G.Walk first last
  first_mem : first ∈ A
  last_mem : last ∈ B
  isPath : walk.IsPath
  internal : ∀ z ∈ walk.support, z ≠ first → z ≠ last → z ∉ A ∪ B

theorem shortest_connector {V : Type} {G : SimpleGraph V} {A B : Set V}
    (hReach : ∃ (a : V) (b : V), a ∈ A ∧ b ∈ B ∧ G.Reachable a b) :
    ∃ P : Connector G A B, ∀ (a b : V) (p : G.Walk a b),
      a ∈ A → b ∈ B → p.IsPath → P.walk.length ≤ p.length := by
  classical
  let possible (n : ℕ) : Prop :=
    ∃ (a b : V) (p : G.Walk a b), a ∈ A ∧ b ∈ B ∧ p.IsPath ∧ p.length = n
  have hex : ∃ n, possible n := by
    obtain ⟨a,b,ha,hb,⟨w⟩⟩ := hReach
    exact ⟨(w.toPath : G.Walk a b).length,a,b,w.toPath,ha,hb,w.toPath.property,rfl⟩
  obtain ⟨a,b,p,ha,hb,hp,hn⟩ := Nat.find_spec hex
  have hmin (x y : V) (q : G.Walk x y) (hx : x ∈ A) (hy : y ∈ B) (hq : q.IsPath) :
      p.length ≤ q.length := by
    rw [hn]
    exact Nat.find_min' hex ⟨x,y,q,hx,hy,hq,rfl⟩
  refine ⟨⟨a,b,p,ha,hb,hp,?_⟩,hmin⟩
  intro z hz hza hzb hAB
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  have hi₀ : 0 < i := by
    by_contra! h
    have hi' : i = 0 := by omega
    exact hza (by simp [hi'])
  have hi' : i < p.length := by
    by_contra! h
    have heq : i = p.length := by omega
    exact hzb (heq ▸ p.getVert_length)
  rcases hAB with hA | hB
  · have hl := hmin _ _ (p.drop i) hA hb (hp.drop i)
    rw [Walk.drop_length] at hl
    omega
  · have hl := hmin _ _ (p.take i) ha hB (hp.take i)
    rw [Walk.take_length, min_eq_left hi] at hl
    omega

theorem exists_connector_avoiding {V : Type} {G : SimpleGraph V}
    {A B S : Set V} (hc : (G.induce Sᶜ).Connected)
    (hA : (A \ S).Nonempty) (hB : (B \ S).Nonempty) :
    ∃ P : Connector G (A \ S) (B \ S), ∀ z ∈ P.walk.support, z ∉ S := by
  classical
  let H := G.induce Sᶜ
  let AS : Set (Sᶜ : Set V) := Subtype.val ⁻¹' A
  let BS : Set (Sᶜ : Set V) := Subtype.val ⁻¹' B
  obtain ⟨a,ha,haS⟩ := hA
  obtain ⟨b,hb,hbS⟩ := hB
  obtain ⟨P,_⟩ := shortest_connector (G := H) (A := AS) (B := BS)
    ⟨⟨a,haS⟩,⟨b,hbS⟩,ha,hb,hc ⟨a,haS⟩ ⟨b,hbS⟩⟩
  let inclusion : H →g G :=
    { toFun := Subtype.val, map_rel' := fun h => h }
  let Q := P.walk.map inclusion
  have hQ : Q.IsPath := (Walk.isPath_map_iff_of_injective (f := inclusion) Subtype.val_injective).mpr P.isPath
  have hSmem {z : V} (hz : z ∈ Q.support) : ∃ u ∈ P.walk.support, u.val = z := by
    rw [Walk.support_map] at hz
    exact List.mem_map.mp hz
  refine ⟨⟨P.first.val,P.last.val,Q,⟨P.first_mem,P.first.property⟩,
    ⟨P.last_mem,P.last.property⟩,hQ,?_⟩,?_⟩
  · intro z hz hza hzb hmem
    obtain ⟨u,hu,rfl⟩ := hSmem hz
    have hua : u ≠ P.first := fun he => hza (congrArg Subtype.val he)
    have hub : u ≠ P.last := fun he => hzb (congrArg Subtype.val he)
    apply P.internal u hu hua hub
    exact hmem.imp And.left And.left
  · intro z hz
    obtain ⟨u,_,rfl⟩ := hSmem hz
    exact u.property

theorem connector_pos_of_disjoint {V : Type} {G : SimpleGraph V} {A B : Set V}
    (h : Disjoint A B) (p : Connector G A B) : 0 < p.walk.length := by
  by_contra! hlen
  have he := Walk.eq_of_length_eq_zero (show p.walk.length = 0 by omega)
  exact Set.disjoint_left.mp h p.first_mem (he.symm ▸ p.last_mem)

/-- Shorten a path without introducing any vertices. -/
theorem trim_connector {V : Type} {G : SimpleGraph V} {A B : Set V}
    {a b : V} (p : G.Walk a b) (ha : a ∈ A) (hb : b ∈ B) :
    ∃ q : Connector G A B, q.walk.support ⊆ p.support := by
  classical
  let W := {v : V | v ∈ p.support}
  let inclusion : G.induce W →g G :=
    { toFun := Subtype.val, map_rel' := fun h => h }
  have lift (u v : V) (q : G.Walk u v) (hq : ∀ z ∈ q.support, z ∈ W) :
      ∃ w : (G.induce W).Walk ⟨u,hq u q.start_mem_support⟩ ⟨v,hq v q.end_mem_support⟩, True := by
    induction q with
    | nil => exact ⟨Walk.nil,trivial⟩
    | @cons u t v hut q ih =>
      have hqt : ∀ z ∈ q.support, z ∈ W := fun z hz => hq z (by simp [hz])
      obtain ⟨tail,_⟩ := ih hqt
      have hadj : (G.induce W).Adj ⟨u,hq u (Walk.cons hut q).start_mem_support⟩
          ⟨t,hqt t q.start_mem_support⟩ := hut
      exact ⟨Walk.cons hadj tail,trivial⟩
  obtain ⟨w,_⟩ := lift a b p (fun _ hz => hz)
  obtain ⟨q,_⟩ := shortest_connector (G := G.induce W)
      (A := Subtype.val ⁻¹' A) (B := Subtype.val ⁻¹' B)
      ⟨_,_,ha,hb,⟨w⟩⟩
  let Q := q.walk.map inclusion
  have hQ : Q.IsPath := (Walk.isPath_map_iff_of_injective
    (f := inclusion) Subtype.val_injective).mpr q.isPath
  have hmem {z : V} (hz : z ∈ Q.support) : ∃ v ∈ q.walk.support, v.val = z := by
    rw [Walk.support_map] at hz
    exact List.mem_map.mp hz
  refine ⟨⟨q.first.val,q.last.val,Q,q.first_mem,q.last_mem,hQ,?_⟩,?_⟩
  · intro z hz hza hzb hAB
    obtain ⟨v,hv,rfl⟩ := hmem hz
    exact q.internal v hv (fun h => hza (congrArg Subtype.val h))
      (fun h => hzb (congrArg Subtype.val h)) hAB
  · intro z hz
    obtain ⟨v,_,rfl⟩ := hmem hz
    exact v.property

end ZhanLongest
