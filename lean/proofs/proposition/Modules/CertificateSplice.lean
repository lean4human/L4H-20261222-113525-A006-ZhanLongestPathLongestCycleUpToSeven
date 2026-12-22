import DisjointSplice

namespace ZhanLongest

theorem certificate_path_contradiction {V : Type} {t : ℕ} {G : V → V → ℤ → Prop}
    {ends : Fin (2*t) → Fin t × Fin t} (X : TrackGeometry G ends)
    (hsymm : ∀ a b w, G a b w → G b a w)
    {c : ℤ} (hbound : ∀ vs ws, 2 ≤ ws.length → vs.head? = vs.getLast? →
      vs.dropLast.Nodup → exchangeEdgeChain G vs ws → ws.sum ≤ c)
    {i j : Fin (2*t)} (hij : i ≠ j) (hinc : ¬ incident (ends i) (ends j))
    (hiord : unorderedEnds (ends i).1 (ends i).2 = ends i)
    (hjord : unorderedEnds (ends j).1 (ends j).2 = ends j)
    {x y : V} (hx : x ∈ TrackInterior X i) (hy : y ∈ TrackInterior X j)
    {Q : ExchangePiece V} (hQ : exchangePath G x y Q) (hones : ∀ w ∈ Q.weights, w = 1)
    (hsite : AvoidsSites X Q)
    (hclearI : ∀ z ∈ Q.interior, z ∉ TrackInterior X i)
    (hclearJ : ∀ z ∈ Q.interior, z ∉ TrackInterior X j)
    (hweight : trackWeight (fun k => (X.piece k).weights.sum) (List.finRange (2*t)) = 2*c)
    (ew : Fin t × Fin t → ℤ)
    (he : ∀ k, k ≠ i → k ≠ j → ew (ends k) = (X.piece k).weights.sum)
    {R : DisjointExchangeCertificate t} (hR : R.Valid ends i j)
    (havail : ∀ a ∈ endPairs false R.firstPath ++ endPairs false R.secondPath,
      ∃ k, ends k = a ∧ k ≠ i ∧ k ≠ j ∧ ∀ z ∈ Q.interior, z ∉ TrackInterior X k) :
    False := by
  obtain ⟨A₁,A₂,hA₁,hA₂,hA⟩ := arms_of_track X hsymm i hiord hx
  obtain ⟨B₁,B₂,hB₁,hB₂,hB⟩ := arms_of_track X hsymm j hjord hy
  have hd := disjoint_certificate_weight hij hweight ew he hR
  have hp := unit_connector_pos hQ hones
  let ok (k : Fin (2*t)) := k ≠ i ∧ k ≠ j ∧ ∀ z ∈ Q.interior, z ∉ TrackInterior X k
  obtain ⟨L₁,hL₁,hok₁⟩ := choose_tracks (ok := ok) (endPairs false R.firstPath)
    (fun a ha => havail a (List.mem_append_left _ ha))
  obtain ⟨L₂,hL₂,hok₂⟩ := choose_tracks (ok := ok) (endPairs false R.secondPath)
    (fun a ha => havail a (List.mem_append_right _ ha))
  have hs₁ := hR.1.nodup_iff.mpr (List.nodup_finRange _)
  have hs₂ := hR.2.1.nodup_iff.mpr (List.nodup_finRange _)
  have hsum (L : List (Fin (2*t))) (pairs : List (Fin t × Fin t))
      (hL : L.map ends = pairs) (hok : ∀ k ∈ L, ok k) :
      trackWeight (fun k => (X.piece k).weights.sum) L = (pairs.map ew).sum := by
    rw [← hL,List.map_map]
    unfold trackWeight
    congr 1
    apply List.map_congr_left
    intro k hk
    exact (he k (hok k hk).1 (hok k hk).2.1).symm
  have hwt₁ := hsum L₁ _ hL₁ hok₁
  have hwt₂ := hsum L₂ _ hL₂ hok₂
  have allPairs : (ends i).1 ≠ (ends j).1 ∧ (ends i).1 ≠ (ends j).2 ∧
      (ends i).2 ≠ (ends j).1 ∧ (ends i).2 ≠ (ends j).2 := by
    unfold incident at hinc
    tauto
  have bound {s r : Fin t} (hsr : s ≠ r) {A B : ExchangePiece V}
      (hA : TrackArm X i s x A) (hB : TrackArm X j r y B)
      {sites : List (Fin t)} (hn : sites.Nodup) (hj : joins s r sites)
      {L : List (Fin (2*t))} (hL : L.map ends = endPairs false sites)
      (hok : ∀ k ∈ L, ok k) :
      A.weights.sum + trackWeight (fun k => (X.piece k).weights.sum) L +
        B.weights.sum + Q.weights.sum ≤ c := by
    obtain ⟨D,hD,hw,hDs⟩ := expand_joining_path X hsymm hn hj hsr hL
    have h := disjoint_splice_weight hsymm hbound hij hsr hA hB hD hDs hQ
      (fun h => (hok i h).1 rfl) (fun h => (hok j h).2.1 rfl) hsite
      (fun k hk => (hok k hk).2.2) hclearI hclearJ
    rwa [hw] at h
  rcases hR.2.2.1 with ⟨hj₁,hj₂⟩ | ⟨hj₁,hj₂⟩
  · have b₁ := bound allPairs.1 hA₁ hB₁ hs₁ hj₁ hL₁ hok₁
    have b₂ := bound allPairs.2.2.2 hA₂ hB₂ hs₂ hj₂ hL₂ hok₂
    omega
  · have b₁ := bound allPairs.2.1 hA₁ hB₂ hs₁ hj₁ hL₁ hok₁
    have b₂ := bound allPairs.2.2.1 hA₂ hB₁ hs₂ hj₂ hL₂ hok₂
    omega

end ZhanLongest
