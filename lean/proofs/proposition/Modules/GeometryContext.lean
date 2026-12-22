import CertCases
import RealGeometry

open SimpleGraph

namespace ZhanLongest

structure GeometryContext {V : Type} {t : ℕ} {ends : Fin (2*t) → Fin t × Fin t}
    (G : SimpleGraph V) (R : V → V → ℤ → Prop) (c : ℤ) (X : TrackGeometry R ends) : Prop where
  symm : ∀ a b w, R a b w → R b a w
  unit_edge : ∀ a b, G.Adj a b → R a b 1
  cycle_bound : ∀ vs ws, 2 ≤ ws.length → vs.head? = vs.getLast? →
    vs.dropLast.Nodup → exchangeEdgeChain R vs ws → ws.sum ≤ c
  total : trackWeight (fun k => (X.piece k).weights.sum) (List.finRange (2*t)) = 2*c
  threshold : (t : ℤ) < c
  unoccupied : ∀ i, ¬ (TrackInterior X i).Nonempty → (X.piece i).weights.sum ≤ 1
  connected : (G.induce (Set.range X.site)ᶜ).Connected

theorem GeometryContext.transport {V : Type} {t : ℕ} {src dst : Fin (2*t) → Fin t × Fin t}
    {G : SimpleGraph V} {R : V → V → ℤ → Prop} {c : ℤ} {X : TrackGeometry R src}
    (E : GeometryContext G R c X)
    (ρ : Equiv.Perm (Fin t)) (τ : Equiv.Perm (Fin (2*t)))
    (he : ∀ i, src (τ i) = mapEnds ρ (dst i)) :
    ∃ Y : TrackGeometry R dst, GeometryContext G R c Y := by
  obtain ⟨Y,hy,hp⟩ := transport_geometry X E.symm ρ τ he
  have hw (i : Fin (2*t)) : (Y.piece i).weights.sum = (X.piece (τ i)).weights.sum := by
    rcases hp i with h | h <;> simp [h]
  have hmem (i : Fin (2*t)) (z : V) : z ∈ TrackInterior Y i ↔ z ∈ TrackInterior X (τ i) := by
    rcases hp i with h | h <;> simp [TrackInterior,h]
  refine ⟨Y,⟨E.symm,E.unit_edge,E.cycle_bound,?_,E.threshold,?_,?_⟩⟩
  · have hperm := trackWeight_perm (fun i => (X.piece i).weights.sum) τ.map_finRange_perm
    rw [E.total] at hperm
    unfold trackWeight at hperm ⊢
    rw [List.map_map] at hperm
    have he : (List.finRange (2*t)).map (fun i => (Y.piece i).weights.sum) =
        (List.finRange (2*t)).map (fun i => (X.piece (τ i)).weights.sum) :=
      List.map_congr_left (fun i _ => hw i)
    rw [he]
    exact hperm
  · intro i hi
    rw [hw]
    apply E.unoccupied
    rintro ⟨z,hz⟩
    exact hi ⟨z,(hmem _ _).mpr hz⟩
  · rw [hy]
    exact E.connected

theorem GeometryContext.from_certificate {V : Type} {t g : ℕ} [NeZero t]
    {G : SimpleGraph V} {R : V → V → ℤ → Prop} {c : ℤ}
    {σ : Equiv.Perm (Fin t)} {X : TrackGeometry R (canonicalEnds (List.ofFn σ))}
    (E : GeometryContext G R c X) (ht : 2 ≤ t) (C : OrderCertificate t g)
    (hv : C.ToursValid) (hsep : C.SeparatesParallel) (ho : C.OrdinaryValid)
    (hs : C.SplitValid) (hmatch : certRel C σ) : False := by
  obtain ⟨a,b,he⟩ := hmatch
  obtain ⟨τ,hτ⟩ := matching_tracks (mapEnds (dihedral a b) ∘ C.ends) (canonicalEnds (List.ofFn σ)) he
  obtain ⟨Y,hY⟩ := E.transport (dihedral a b) τ hτ
  let F : OrderExchangeContext C G R c :=
    ⟨Y,hY.symm,hY.unit_edge,hY.cycle_bound,hY.total,hY.threshold,hY.unoccupied,hY.connected⟩
  exact F.contradiction ht hv hsep ho hs

theorem original_geometry {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} (hk : 2 ≤ k) (hconn : IsKConnected G k)
    {a b v : V} {P : G.Walk a b} {C : G.Walk v v}
    (hp : IsDetour P) (hc : IsCummerbund C)
    (hsmall : (P.support.toFinset ∩ C.support.toFinset).card < k) :
    let t := (P.support.toFinset ∩ C.support.toFinset).card
    let R := closingRelation G a b ((C.length : ℤ)-P.length)
    ∃ σ : Equiv.Perm (Fin t), ∃ X : TrackGeometry R (canonicalEnds (List.ofFn σ)),
      GeometryContext G R (C.length : ℤ) X := by
  classical
  let S := P.support.toFinset ∩ C.support.toFinset
  let R := closingRelation G a b ((C.length : ℤ)-P.length)
  have hS : 2 ≤ S.card := two_common_of_kconnected hk hconn hp hc
  obtain ⟨hlP,hlC⟩ := length_bounds hk hconn hp hc
  obtain ⟨D,hD,hwD⟩ := detour_weighted_round hp.1 (C.length : ℤ)
  obtain ⟨B,hB,hwB⟩ := cycle_weighted_round (a := a) (b := b) hc.1 ((C.length : ℤ)-P.length)
  obtain ⟨red,hr,hred⟩ := segmented_round_exists (S := S) D
    (fun z hz => hD.symm ▸ List.mem_toFinset.mp (Finset.mem_inter.mp hz).1) hS
  obtain ⟨blue,hb,hblue⟩ := segmented_round_exists (S := S) B
    (fun z hz => (hB z).mpr (List.mem_toFinset.mp (Finset.mem_inter.mp hz).2)) hS
  have hd : ∀ p ∈ red.segments, ∀ q ∈ blue.segments, p.piece.interior.Disjoint q.piece.interior := by
    intro p hp' q hq z hz hz'
    have hzP := hred p hp' z hz
    rw [hD] at hzP
    have hzC := (hB z).mp (hblue q hq z hz')
    exact red.interior_out p hp' z hz (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hzP,List.mem_toFinset.mpr hzC⟩)
  obtain ⟨σ,X,hRange,hSum⟩ := build_geometry_from_rounds red blue closingRelation_symm hS hd
  refine ⟨σ,X,⟨closingRelation_symm,fun _ _ h => Or.inl ⟨h,rfl⟩,closing_cycle_weight hp hc hlP,?_,?_,?_,?_⟩⟩
  · rw [hSum,hr,hb,hwD,hwB]
    omega
  · dsimp [S] at *
    omega
  · intro i hi
    apply single_weight_le_one (by omega : (C.length : ℤ) - P.length ≤ 1) (X.path i)
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    exact hi ⟨z,hz⟩
  · rw [hRange]
    exact hconn.2 S hsmall

end ZhanLongest
