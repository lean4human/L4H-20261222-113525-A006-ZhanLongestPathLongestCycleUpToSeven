import WeightedRounds
import TwoConnected

open SimpleGraph

namespace ZhanLongest

structure SegmentedRound {V : Type} (R : V → V → ℤ → Prop) (S : Set V) where
  segments : List (TrackSegment V)
  firsts : List V
  firsts_eq : firsts = segments.map TrackSegment.first
  firsts_nodup : firsts.Nodup
  firsts_mem : ∀ z, z ∈ firsts ↔ z ∈ S
  paths : ∀ p ∈ segments, exchangePath R p.first p.last p.piece
  interior_out : ∀ p ∈ segments, ∀ z ∈ p.piece.interior, z ∉ S
  interior_disjoint : ∀ p ∈ segments, ∀ q ∈ segments, p ≠ q →
    p.piece.interior.Disjoint q.piece.interior
  endpoints : segments.map (fun p => (p.first,p.last)) = firsts.zip (firsts.rotate 1)

theorem segmented_round_exists {V : Type} [DecidableEq V] {R : V → V → ℤ → Prop}
    {S : Finset V} {a : V} (D : WeightedRound R a)
    (hS : ∀ z ∈ S, z ∈ (a :: D.tail).dropLast) (hcard : 2 ≤ S.card) :
    ∃ E : SegmentedRound R (↑S : Set V),
      (E.segments.map fun p => p.piece.weights.sum).sum = D.weights.sum ∧
      ∀ p ∈ E.segments, ∀ z ∈ p.piece.interior, z ∈ (a :: D.tail).dropLast := by
  classical
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨Q,hQw,hQp⟩ := D.rotateAt (hS s hs)
  have hsq : s ∈ (↑S : Set V) := hs
  obtain ⟨P,hP⟩ := Segments.exists_of_run hsq hsq Q.closed Q.edges
  let sites := P.map TrackSegment.first
  have hsites : sites = (s :: Q.tail).dropLast.filter (fun z => decide (z ∈ (↑S : Set V))) := hP.firsts.symm
  have hsn : sites.Nodup := hsites ▸ Q.nodup.filter _
  have hmem (z : V) : z ∈ sites ↔ z ∈ S := by
    rw [hsites,List.mem_filter]
    simp only [decide_eq_true_eq,Finset.mem_coe]
    exact ⟨And.right,fun hz => ⟨hQp.mem_iff.mpr (hS z hz),hz⟩⟩
  have hlen : sites.length = S.card := by
    rw [← List.toFinset_card_of_nodup hsn]
    congr 1
    ext z
    simpa using hmem z
  have hplen : P.length = S.card := by simpa [sites] using hlen
  have hne := hP.closed_distinct Q.nodup (by omega)
  let E : SegmentedRound R (↑S : Set V) :=
    ⟨P,sites,rfl,hsn,hmem,hP.paths Q.nodup hne,
      fun p hp => (hP.members p hp).2.2.1,
      fun p hp q hq hn => hP.interiors_disjoint Q.nodup hp hq hn,
      hP.closed_endpoints⟩
  refine ⟨E,hP.weight_sum.symm.trans hQw,?_⟩
  intro p hp z hz
  apply hQp.mem_iff.mp
  rw [hP.vertices,List.dropLast_concat]
  exact List.mem_flatMap.mpr ⟨p,hp,List.mem_cons_of_mem _ hz⟩

theorem single_weight_le_one {V : Type} {G : SimpleGraph V}
    {a b u : V} {P : G.Walk a b} {C : G.Walk u u}
    (hp : (C.length : ℤ) - P.length ≤ 1)
    {Q : ExchangePiece V} {x y : V}
    (hQ : exchangePath (closingRelation G a b ((C.length : ℤ)-P.length)) x y Q)
    (hEmpty : Q.interior = []) : Q.weights.sum ≤ 1 := by
  have hlen := hQ.2.1
  simp [exchangeVertices,hEmpty] at hlen
  obtain ⟨w,hw⟩ := List.length_eq_one_iff.mp (by omega : Q.weights.length = 1)
  have hs := (edgeRun_iff _ _ _ _).mpr hQ.2
  rw [hEmpty,hw] at hs
  have hw' : closingRelation G a b ((C.length : ℤ)-P.length) x y w := hs.1
  rw [hw,List.sum_singleton]
  rcases hw' with h | h <;> omega

end ZhanLongest
