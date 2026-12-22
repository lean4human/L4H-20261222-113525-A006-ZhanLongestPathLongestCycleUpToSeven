import SimpleCycles

open SimpleGraph

namespace ZhanLongest

/-- Choose the longer of the two arcs of a cycle between prescribed vertices. -/
theorem long_cycle_arc {V : Type} [DecidableEq V] {G : SimpleGraph V} {v a b : V}
    {C : G.Walk v v} (hC : C.IsCycle) (ha : a ∈ C.support) (hb : b ∈ C.support) (hab : a ≠ b) :
    ∃ (P : G.Walk a b), P.IsPath ∧ P.support ⊆ C.support ∧ C.length ≤ 2 * P.length := by
  obtain ⟨P,Q,hP,hQ,hPc,hQc,he⟩ := cycle_arcs hC ha hb hab
  have hlen := he.length_eq
  rw [Walk.length_edges, Walk.length_edges, Walk.length_append] at hlen
  by_cases h : Q.length ≤ P.length
  · exact ⟨P,hP,hPc,by omega⟩
  · refine ⟨Q.reverse,hQ.reverse,?_,?_⟩
    · intro z hz
      apply hQc
      simpa only [Walk.support_reverse, List.mem_reverse] using hz
    · simpa only [Walk.length_reverse] using (show C.length ≤ 2*Q.length by omega)

theorem subpath_index {V : Type} {G : SimpleGraph V} {a b : V}
    {P : G.Walk a b} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ P.length) :
    ∃ M : G.Walk (P.getVert i) (P.getVert j),
      M = (P.drop i |>.take (j-i)).copy rfl (by rw [Walk.drop_getVert]; congr 1; omega) ∧
      M.length = j-i ∧ (∀ z, z ∈ M.support ↔ ∃ t, i ≤ t ∧ t ≤ j ∧ P.getVert t = z) := by
  have he : (P.drop i).getVert (j-i) = P.getVert j := by
    rw [Walk.drop_getVert]
    congr 1
    omega
  let M := ((P.drop i).take (j-i)).copy rfl he
  have hlen : ((P.drop i).take (j-i)).length = j-i := by
    rw [Walk.take_length, Walk.drop_length, min_eq_left (by omega)]
  refine ⟨M,rfl,by simpa [M] using hlen,?_⟩
  intro z
  rw [show M.support = ((P.drop i).take (j-i)).support by simp [M]]
  constructor
  · intro hz
    obtain ⟨l,hl,hl'⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    rw [hlen] at hl'
    have he : min (j-i) l = l := min_eq_right hl'
    rw [Walk.take_getVert, he, Walk.drop_getVert] at hl
    exact ⟨i+l,by omega,by omega,hl⟩
  · rintro ⟨t,hit,htj,ht⟩
    apply Walk.mem_support_iff_exists_getVert.mpr
    refine ⟨t-i,?_ ,by rw [hlen]; omega⟩
    have he : min (j-i) (t-i) = t-i := min_eq_right (by omega)
    rw [Walk.take_getVert, he, Walk.drop_getVert, show i+(t-i)=t by omega]
    exact ht

end ZhanLongest
