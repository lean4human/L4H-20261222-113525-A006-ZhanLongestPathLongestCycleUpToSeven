import Mathlib

open SimpleGraph

namespace ZhanLongest

theorem append_path_of_meet_endpoint {V : Type} {G : SimpleGraph V} {a b c : V}
    {P : G.Walk a b} {Q : G.Walk b c} (hp : P.IsPath) (hq : Q.IsPath)
    (h : ∀ z ∈ P.support, z ∈ Q.support → z = b) : (P.append Q).IsPath := by
  refine (Walk.isPath_append P Q).mpr ⟨hp,hq.tail,?_⟩
  intro z hz hzt
  have he := h z hz (List.mem_of_mem_tail hzt)
  subst z
  exact (List.nodup_cons.mp (Q.cons_tail_support ▸ hq.support_nodup)).1 hzt

theorem cycle_of_two_paths {V : Type} {G : SimpleGraph V} {a b : V}
    {P : G.Walk a b} {Q : G.Walk b a} (hp : P.IsPath) (hq : Q.IsPath)
    (h : ∀ z ∈ P.support, z ∈ Q.support → z = a ∨ z = b)
    (hlen : 3 ≤ P.length + Q.length) : (P.append Q).IsCycle := by
  refine hp.isCycle_append hq ?_ (by omega)
  intro z hpz hqz
  rcases h z (List.mem_of_mem_tail hpz) (List.mem_of_mem_tail hqz) with rfl | rfl
  · exact (List.nodup_cons.mp (P.cons_tail_support ▸ hp.support_nodup)).1 hpz
  · exact (List.nodup_cons.mp (Q.cons_tail_support ▸ hq.support_nodup)).1 hqz

theorem cycle_arcs {V : Type} [DecidableEq V] {G : SimpleGraph V} {v a b : V}
    {C : G.Walk v v} (hC : C.IsCycle) (ha : a ∈ C.support) (hb : b ∈ C.support) (hab : a ≠ b) :
    ∃ (P : G.Walk a b) (Q : G.Walk b a), P.IsPath ∧ Q.IsPath ∧
      P.support ⊆ C.support ∧ Q.support ⊆ C.support ∧
      (P.append Q).edges.Perm C.edges := by
  let R := C.rotate a ha
  have hR : R.IsCycle := hC.rotate ha
  have hm (z : V) : z ∈ R.support ↔ z ∈ C.support := C.mem_support_rotate_iff a ha
  have hbR := (hm b).mpr hb
  let P := R.takeUntil b hbR
  let Q := R.dropUntil b hbR
  have he : P.append Q = R := Walk.take_spec R hbR
  have hpq : (P.append Q).IsCycle := he ▸ hR
  have hP : ¬ P.Nil := fun h => hab h.eq
  have hQ : ¬ Q.Nil := fun h => hab h.eq.symm
  refine ⟨P,Q,hpq.isPath_of_append_left hQ,hpq.isPath_of_append_right hP,?_,?_,?_⟩
  · intro z hz
    apply (hm z).mp
    exact he ▸ Walk.support_subset_support_append_left P Q hz
  · intro z hz
    apply (hm z).mp
    exact he ▸ Walk.support_subset_support_append_right P Q hz
  · rw [he]
    exact (C.rotate_edges a ha).perm

end ZhanLongest
