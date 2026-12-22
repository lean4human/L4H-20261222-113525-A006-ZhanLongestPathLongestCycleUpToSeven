import RealGeometry
import ParallelOrderTables

namespace ZhanLongest

def mapEnds {t : ℕ} (ρ : Fin t → Fin t) (p : Fin t × Fin t) : Fin t × Fin t :=
  unorderedEnds (ρ p.1) (ρ p.2)

theorem matching_tracks {t : ℕ} (f g : Fin (2*t) → Fin t × Fin t)
    (h : ((List.finRange (2*t)).map f).Perm ((List.finRange (2*t)).map g)) :
    ∃ τ : Equiv.Perm (Fin (2*t)), ∀ i, g (τ i) = f i := by
  classical
  have hs (a : Fin t × Fin t) : Fintype.card {i : Fin (2*t) // f i = a} =
      Fintype.card {i : Fin (2*t) // g i = a} := by
    have he := h.count_eq a
    have hc (h : Fin (2*t) → Fin t × Fin t) :
        ((List.finRange (2*t)).map h).count a = Fintype.card {i : Fin (2*t) // h i = a} := by
      rw [List.count_eq_length_filter,List.filter_map,List.length_map]
      let l := (List.finRange (2*t)).filter (fun i => h i == a)
      have hln : l.Nodup := (List.nodup_finRange _).filter _
      change l.length = _
      rw [← List.toFinset_card_of_nodup hln]
      have hl : l.toFinset = Finset.univ.filter (fun i => h i = a) := by
        ext i
        simp [l]
      rw [hl,Fintype.card_subtype]
    rwa [hc f,hc g] at he
  let τ := Equiv.ofFiberEquiv (f := f) (g := g) (fun a =>
    (Fintype.equivOfCardEq (hs a)))
  exact ⟨τ,fun i => Equiv.ofFiberEquiv_map _ _⟩

theorem transport_geometry {V : Type} {t : ℕ} {R : V → V → ℤ → Prop}
    {src dst : Fin (2*t) → Fin t × Fin t} (X : TrackGeometry R src)
    (hsymm : ∀ a b w, R a b w → R b a w)
    (ρ : Equiv.Perm (Fin t)) (τ : Equiv.Perm (Fin (2*t)))
    (he : ∀ i, src (τ i) = mapEnds ρ (dst i)) :
    ∃ Y : TrackGeometry R dst, Set.range Y.site = Set.range X.site ∧
      (∀ i, Y.piece i = X.piece (τ i) ∨
        Y.piece i = ⟨(X.piece (τ i)).interior.reverse,(X.piece (τ i)).weights.reverse⟩) := by
  classical
  let site := X.site ∘ ρ
  let p (i : Fin (2*t)) : ExchangePiece V :=
    if (src (τ i)).1 = ρ (dst i).1 then X.piece (τ i)
    else ⟨(X.piece (τ i)).interior.reverse,(X.piece (τ i)).weights.reverse⟩
  have hor (i : Fin (2*t)) :
      (ρ (dst i).1 = (src (τ i)).1 ∧ ρ (dst i).2 = (src (τ i)).2) ∨
      (ρ (dst i).1 = (src (τ i)).2 ∧ ρ (dst i).2 = (src (τ i)).1) :=
    unorderedEnds_eq_or ((he i).symm.trans (Prod.eta _).symm)
  have hpath (i) : exchangePath R (site (dst i).1) (site (dst i).2) (p i) := by
    by_cases h : (src (τ i)).1 = ρ (dst i).1
    · have hlast : ρ (dst i).2 = (src (τ i)).2 := by
        rcases hor i with h₁ | h₂
        · exact h₁.2
        · exact h₂.2.trans (h.trans h₂.1)
      rw [show p i = X.piece (τ i) by simp [p,h]]
      change exchangePath R (X.site (ρ (dst i).1)) (X.site (ρ (dst i).2)) _
      rw [← h,hlast]
      exact X.path (τ i)
    · obtain ⟨h₁,h₂⟩ := (hor i).resolve_left (fun he => h he.1.symm)
      rw [show p i = ⟨(X.piece (τ i)).interior.reverse,(X.piece (τ i)).weights.reverse⟩ by simp [p,h]]
      change exchangePath R (X.site (ρ (dst i).1)) (X.site (ρ (dst i).2)) _
      rw [h₁,h₂]
      exact reverse_piece_path hsymm _ _ _ (X.path (τ i))
  have hmem (i : Fin (2*t)) (z : V) : z ∈ (p i).interior ↔ z ∈ (X.piece (τ i)).interior := by
    by_cases h : (src (τ i)).1 = ρ (dst i).1 <;> simp [p,h]
  let Y : TrackGeometry R dst := {
    site := site
    site_inj := X.site_inj.comp ρ.injective
    piece := p
    path := hpath
    avoids_sites := fun i s hz => X.avoids_sites (τ i) (ρ s) ((hmem i _).mp hz)
    disjoint_interiors := fun i j hij z hi hj =>
      X.disjoint_interiors (τ i) (τ j) (fun h => hij (τ.injective h)) ((hmem i z).mp hi) ((hmem j z).mp hj)
  }
  refine ⟨Y,?_,?_⟩
  · change Set.range (X.site ∘ ρ) = Set.range X.site
    rw [Set.range_comp,ρ.surjective.range_eq,Set.image_univ]
  · intro i
    change p i = _ ∨ p i = _
    by_cases h : (src (τ i)).1 = ρ (dst i).1 <;> simp [p,h]

end ZhanLongest
