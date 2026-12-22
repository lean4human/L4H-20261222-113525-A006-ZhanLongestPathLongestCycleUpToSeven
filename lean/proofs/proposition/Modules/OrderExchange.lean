import ConnectorPieces
import ParallelWeights

open SimpleGraph

namespace ZhanLongest

structure OrderExchangeContext {V : Type} {t g : ℕ} (C : OrderCertificate t g)
    (G : SimpleGraph V) (R : V → V → ℤ → Prop) (c : ℤ) where
  X : TrackGeometry R C.ends
  symm : ∀ a b w, R a b w → R b a w
  unit_edge : ∀ a b, G.Adj a b → R a b 1
  cycle_bound : ∀ vs ws, 2 ≤ ws.length → vs.head? = vs.getLast? →
    vs.dropLast.Nodup → exchangeEdgeChain R vs ws → ws.sum ≤ c
  total : trackWeight (fun k => (X.piece k).weights.sum) (List.finRange (2*t)) = 2*c
  threshold : (t : ℤ) < c
  unoccupied : ∀ i, ¬ (TrackInterior X i).Nonempty → (X.piece i).weights.sum ≤ 1
  connected : (G.induce (Set.range X.site)ᶜ).Connected

variable {V : Type} {t g : ℕ} {C : OrderCertificate t g} {G : SimpleGraph V}
  {R : V → V → ℤ → Prop} {c : ℤ} (E : OrderExchangeContext C G R c)

theorem OrderExchangeContext.tour_bound (ht : 2 ≤ t) (U : TourCertificate t) (hU : U.Valid C.ends) :
    trackWeight (fun i => (E.X.piece i).weights.sum) U.tracks ≤ c :=
  TourCertificate.weight_le E.X E.symm ht c E.cycle_bound U hU

private theorem OrderExchangeContext.outside (i : Fin (2*t)) :
    TrackInterior E.X i ⊆ (Set.range E.X.site)ᶜ := by
  rintro z hz ⟨s,rfl⟩
  exact E.X.avoids_sites i s hz

private theorem OrderExchangeContext.uncovers (ht : 2 ≤ t) (U : TourCertificate t)
    (hU : U.Valid C.ends) :
    ∃ i, (TrackInterior E.X i).Nonempty ∧ i ∉ U.tracks := by
  classical
  have h := no_covering_tour (occupied := {i | (TrackInterior E.X i).Nonempty})
    E.threshold E.total (E.tour_bound ht) E.unoccupied U hU
  push Not at h
  exact h

private theorem connector_piece {C : OrderCertificate t g} (E : OrderExchangeContext C G R c)
    {opp : Fin (2*t) → Fin (2*t) → Prop}
    (q : OppositeConnector G (TrackInterior E.X) opp (Set.range E.X.site)) (hne : q.i ≠ q.j) :
    ∃ Q : ExchangePiece V, exchangePath R q.x q.y Q ∧ (∀ w ∈ Q.weights, w = 1) ∧
      AvoidsSites E.X Q ∧ ∀ i, InteriorClear q i → ∀ z ∈ Q.interior, z ∉ TrackInterior E.X i := by
  have hxy : q.x ≠ q.y := fun h => E.X.disjoint_interiors _ _ hne q.hx (h.symm ▸ q.hy)
  obtain ⟨Q,hQ,hu,_,hs⟩ := Walk.asExchangePiece E.unit_edge q.walk q.isPath hxy
  refine ⟨Q,hQ,hu,?_,?_⟩
  · intro z hz s h
    exact q.avoids z (hs z hz).1 ⟨s,h⟩
  · intro i hi z hz
    exact hi z (hs z hz).1 (hs z hz).2.1 (hs z hz).2.2

private theorem agreed_endpoint_weights (ht : 2 ≤ t) (hv : C.ToursValid) (hs : C.SeparatesParallel) :
    ∃ ew : Fin t × Fin t → ℤ, ∀ k, ew (C.ends k) = (E.X.piece k).weights.sum := by
  classical
  let W (k : Fin (2*t)) := (E.X.piece k).weights.sum
  let ew (p : Fin t × Fin t) := if h : ∃ i, C.ends i = p then W (Classical.choose h) else 0
  refine ⟨ew,fun i => ?_⟩
  have h : ∃ j, C.ends j = C.ends i := ⟨i,rfl⟩
  simp only [ew,dite_eq_left h]
  exact selected_pair_weight_eq C hv hs E.total (E.tour_bound ht) (Classical.choose_spec h)

private theorem exists_remaining_copy {i j : Fin (2*t)} {P : DisjointExchangeCertificate t}
    (hP : P.Valid C.ends i j) {a : Fin t × Fin t}
    (ha : a ∈ endPairs false P.firstPath ++ endPairs false P.secondPath) :
    ∃ k, C.ends k = a ∧ k ≠ i ∧ k ≠ j := by
  obtain ⟨k,hk,hke⟩ := List.mem_map.mp (hP.2.2.2.mem_iff.mp ha)
  have hk' := ((List.nodup_finRange (2*t)).erase i).mem_erase_iff.mp hk
  exact ⟨k,hke,((List.nodup_finRange (2*t)).mem_erase_iff.mp hk'.2).1,hk'.1⟩

private theorem OrderExchangeContext.disjoint_case (ht : 2 ≤ t) (hv : C.ToursValid)
    (hsep : C.SeparatesParallel)
    {opp : Fin (2*t) → Fin (2*t) → Prop}
    (q : OppositeConnector G (TrackInterior E.X) opp (Set.range E.X.site)) (hij : q.i ≠ q.j)
    (hinc : ¬ incident (C.ends q.i) (C.ends q.j)) (hi : InteriorClear q q.i)
    (hj : InteriorClear q q.j) {P : DisjointExchangeCertificate t} (hP : P.Valid C.ends q.i q.j)
    (hav : ∀ a ∈ endPairs false P.firstPath ++ endPairs false P.secondPath,
      ∃ k, C.ends k = a ∧ k ≠ q.i ∧ k ≠ q.j ∧ InteriorClear q k) : False := by
  obtain ⟨Q,hQ,hu,hsite,hclear⟩ := connector_piece E q hij
  obtain ⟨ew,he⟩ := agreed_endpoint_weights E ht hv hsep
  apply certificate_path_contradiction E.X E.symm E.cycle_bound hij hinc
    (canonicalEnds_sorted C.blue q.i) (canonicalEnds_sorted C.blue q.j)
    q.hx q.hy hQ hu hsite (hclear _ hi) (hclear _ hj) E.total ew (fun k _ _ => he k) hP
  intro a ha
  obtain ⟨k,he,hki,hkj,hk⟩ := hav a ha
  exact ⟨k,he,hki,hkj,hclear _ hk⟩

private theorem reverse_shortest {track : Fin (2*t) → Set V} {sites : Set V}
    {opp : Fin (2*t) → Fin (2*t) → Prop} (hs : ∀ i j, opp i j → opp j i)
    (q : OppositeConnector G track opp sites)
    (hm : ∀ p : OppositeConnector G track opp sites, q.walk.length ≤ p.walk.length) :
    ∃ r : OppositeConnector G track opp sites, r.i = q.j ∧ r.j = q.i ∧
      ∀ p : OppositeConnector G track opp sites, r.walk.length ≤ p.walk.length := by
  let r : OppositeConnector G track opp sites :=
    ⟨q.j,q.i,q.y,q.x,q.walk.reverse,q.hy,q.hx,hs _ _ q.relation,q.isPath.reverse,
      fun z hz => q.avoids z (by simpa only [Walk.support_reverse,List.mem_reverse] using hz)⟩
  exact ⟨r,rfl,rfl,fun p => by simpa [r,Walk.length_reverse] using hm p⟩

private theorem OrderExchangeContext.ordinary_case (ht : 2 ≤ t) (hv : C.ToursValid)
    (hsep : C.SeparatesParallel) (ho : C.OrdinaryValid)
    (hres : ∀ i, (TrackInterior E.X i).Nonempty → C.residual i) : False := by
  classical
  let occupied := {i | (TrackInterior E.X i).Nonempty}
  have hex : ∃ i j, C.partition.opposite i j ∧
      (TrackInterior E.X i).Nonempty ∧ (TrackInterior E.X j).Nonempty := by
    rcases C.partition.cover_or_opposite occupied with ⟨pick,hpick⟩ | ⟨i,hi,j,hj,hopp⟩
    · obtain ⟨U,hUm,hU⟩ := hv.2 pick
      obtain ⟨i,hi,hiU⟩ := OrderExchangeContext.uncovers E ht U (hv.1 _ hUm)
      exact (hiU (hU.mem_iff.mpr ((selected_contains_iff C pick i).mpr (hpick hi)))).elim
    · exact ⟨i,j,hopp,hi,hj⟩
  obtain ⟨q,hmin⟩ := shortest_opposite_connector E.connected E.outside hex
  have orient : ∃ q : OppositeConnector G (TrackInterior E.X) C.partition.opposite (Set.range E.X.site),
      C.sides q.i = false ∧ ∀ p : OppositeConnector G (TrackInterior E.X) C.partition.opposite (Set.range E.X.site), q.walk.length ≤ p.walk.length := by
    by_cases hi : C.sides q.i = false
    · exact ⟨q,hi,hmin⟩
    · obtain ⟨r,hr,_,hrm⟩ := reverse_shortest (fun _ _ h => ⟨h.1.symm,h.2.symm⟩) q hmin
      have hne : C.sides q.i ≠ C.sides q.j := q.relation.2
      have hj : C.sides q.j = false := by
        cases h₁ : C.sides q.i <;> cases h₂ : C.sides q.j <;> simp_all
      exact ⟨r,hr ▸ hj,hrm⟩
  obtain ⟨q,hs,hmin⟩ := orient
  have hop : C.opposite q.i q.j := q.relation
  have hij : q.i ≠ q.j := fun he => hop.2 (congrArg C.sides he)
  by_cases hinc : incident (C.ends q.i) (C.ends q.j)
  · obtain ⟨U,W,hU,hW,hwU,hwW,hiU,hjU,hjW,hiW,hcU,hcW⟩ :=
      opposite_connector_tours C hv q hmin E.total (E.tour_bound ht)
    obtain ⟨Q,hQ,hu,hs,hclear⟩ := connector_piece E q hij
    exact incident_exchange_contradiction E.X E.symm E.cycle_bound hij hinc hU hW hwU hwW
      hiU hjW hiW hjU q.hx q.hy hQ hu hs (fun k hk => hclear k (hcU k hk))
      (fun k hk => hclear k (hcW k hk))
  · obtain ⟨P,_,hP,hav⟩ := ho q.i q.j hop hs (hres _ ⟨_,q.hx⟩) (hres _ ⟨_,q.hy⟩) hinc
    have hi : InteriorClear q q.i :=
      fun z hz hx hy => TrackPartition.connector_has_clear_group q hmin hz hx hy rfl
    have hj : InteriorClear q q.j :=
      fun z hz hx hy => TrackPartition.connector_has_clear_group q hmin hz hx hy hop.1.symm
    apply OrderExchangeContext.disjoint_case E ht hv hsep q hij hinc hi hj hP
    intro a ha
    obtain ⟨k,hki,hkj,he,hk⟩ := ordinary_clean_track C q hmin (hav a ha)
    exact ⟨k,he,hki,hkj,hk⟩

include E in
theorem OrderExchangeContext.contradiction (ht : 2 ≤ t) (hv : C.ToursValid)
    (hsep : C.SeparatesParallel) (ho : C.OrdinaryValid) (hs : C.SplitValid) : False := by
  classical
  cases hc : C.split with
  | none =>
    apply OrderExchangeContext.ordinary_case E ht hv hsep ho
    intro i _
    simp [OrderCertificate.residual,hc]
  | some S =>
    rw [OrderCertificate.SplitValid,hc] at hs
    obtain ⟨hcov,huses,hpairs⟩ := hs
    obtain ⟨k,hko,hkn⟩ := OrderExchangeContext.uncovers E ht S.cover hcov
    have hkr : C.residual k := by
      simp only [OrderCertificate.residual,hc,bne_iff_ne]
      exact fun h => hkn (huses k h)
    by_cases hex : ∃ l, (TrackInterior E.X l).Nonempty ∧
        (decide (l ∈ S.family) : Bool) = S.coverUsesFamily
    · obtain ⟨l,hlo,hl⟩ := hex
      have hp : ∃ i j, (i ∈ S.family ∧ j ∉ S.family) ∧
          (TrackInterior E.X i).Nonempty ∧ (TrackInterior E.X j).Nonempty := by
        cases hside : S.coverUsesFamily
        · exact ⟨k,l,⟨by simpa [OrderCertificate.residual,hc,hside] using hkr,
            by simpa [hside] using hl⟩,hko,hlo⟩
        · exact ⟨l,k,⟨by simpa [hside] using hl,
            by simpa [OrderCertificate.residual,hc,hside] using hkr⟩,hlo,hko⟩
      let family : Set (Fin (2*t)) := {i | i ∈ S.family}
      obtain ⟨q,hmin⟩ := shortest_opposite_connector E.connected E.outside
        (opposite := fun i j => i ∈ family ∧ j ∉ family) hp
      have hclear := three_way_split q hmin
      have hij : q.i ≠ q.j := fun h => q.relation.2 (h ▸ q.relation.1)
      have hcases := hpairs q.i q.j q.relation.1 q.relation.2
      by_cases hinc : incident (C.ends q.i) (C.ends q.j)
      · obtain ⟨U,_,hU,hW,hcomp,hi,hj⟩ := hcases.1 hinc
        have hn := hcomp.nodup_iff.mpr (List.nodup_finRange _)
        have hji := (List.nodup_append'.mp hn).2.2
        obtain ⟨hw₁,hw₂⟩ := complementary_weights E.total (E.tour_bound ht) hU hW hcomp
        obtain ⟨Q,hQ,hu,hs,hQclear⟩ := connector_piece E q hij
        exact incident_exchange_contradiction E.X E.symm E.cycle_bound hij hinc hU hW hw₁ hw₂
          hi hj (hji hi) (fun h => hji h hj) q.hx q.hy hQ hu hs
          (fun k _ => hQclear k (hclear k)) (fun k _ => hQclear k (hclear k))
      · obtain ⟨P,_,hP⟩ := hcases.2 hinc
        apply OrderExchangeContext.disjoint_case E ht hv hsep q hij hinc (hclear _) (hclear _) hP
        intro a ha
        obtain ⟨j,hj,h₁,h₂⟩ := exists_remaining_copy hP ha
        exact ⟨j,hj,h₁,h₂,hclear j⟩
    · apply OrderExchangeContext.ordinary_case E ht hv hsep ho
      intro i hi
      simp only [OrderCertificate.residual,hc,bne_iff_ne]
      exact fun he => hex ⟨i,hi,he⟩

end ZhanLongest
